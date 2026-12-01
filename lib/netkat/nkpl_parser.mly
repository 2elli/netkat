%{
let constants = ((Hashtbl.create 10) : (string,int) Hashtbl.t)
let macros = ((Hashtbl.create 10) : (string,Nkexp.t) Hashtbl.t)

let get_constant s = Hashtbl.find_opt constants s

let get_macro s = match (Hashtbl.find_opt macros s) with
| None -> Nkexp.Var(s)
| Some(e) -> e

let add_constant s i = Hashtbl.replace constants s i
let add_macro s e = Hashtbl.replace macros s e

(* UPDATE-04: the source line of a rule, for declaration errors. The lexer
   reads one token ahead, so this is the line of the token after the rule's
   first one, which for every rule using it is on the same line. *)
let line (p : Lexing.position) = p.Lexing.pos_lnum
%}

%token LPAR RPAR EOF
%token RANGESUM IMPORT CHECK PRINT TIKZ EQUIV NEQUIV LEQ FOR DO IN DOTDOT
%token NETSRC
%token NETDST
%token <Cidr.t> CIDR
%token INTERFACE ALWAYS SOMETIMES
%token <string * string> BIND
%token <string> HEXADDR
%token <string * string> ANNOT
%token ARROW LAMBDA
%token PLUS DIFF AND DOT STAR NEG XOR
%token FWD BWD EXISTS FORALL REP SIMULATE LBRACE RBRACE LCURLY RCURLY COM
%token EXHAUSTIVE BESTEFFORT
%token NTST TST MOD
%token SKIP DROP DUP
%token NEWLINE
%token <string> IDENT
%token <string> FILENAME
%token <int> NUM

%start <Nkcmd.t list> nkpl_file
%start <Nkcmd.t option> single_cmd
%start <Nkexp.t> single_exp

%%

nkpl_file:
  | NEWLINE*; r=nkpl_cmd_list; EOF { r }
  ;

single_cmd:
  | r=nkpl_cmd; EOF { Some r }
  | EOF { None }
  ;

single_exp:
  | r=nk_sum; EOF { r }
  ;

nkpl_cmd_list:
  | r=nkpl_cmd; NEWLINE* { [r] }
  | r=nkpl_cmd; NEWLINE+; rs=nkpl_cmd_list { r::rs }
  ;

nkpl_cmd:
  | IMPORT; fn = FILENAME { Nkcmd.Import fn }
  | CHECK; tag=check_tag; e1=nk_exp; EQUIV; e2=nk_exp { Nkcmd.Check (tag, true, e1, e2) }
  | CHECK; tag=check_tag; e1=nk_exp; NEQUIV; e2=nk_exp { Nkcmd.Check (tag, false, e1, e2) }
  | CHECK; tag=check_tag; e1=nk_exp; LEQ; e2=nk_exp { Nkcmd.Check (tag, true, Nkexp.Union([e1;e2]), e2) }
  (* UPDATE-04: check modes over opaque predicates (Nkopaque, Interp) *)
  | CHECK; q=quant; tag=check_tag; e1=nk_exp; EQUIV; e2=nk_exp { Nkcmd.QCheck (q, tag, true, e1, e2) }
  | CHECK; q=quant; tag=check_tag; e1=nk_exp; NEQUIV; e2=nk_exp { Nkcmd.QCheck (q, tag, false, e1, e2) }
  | CHECK; q=quant; tag=check_tag; e1=nk_exp; LEQ; e2=nk_exp { Nkcmd.QCheck (q, tag, true, Nkexp.Union([e1;e2]), e2) }
  (* UPDATE-04: declarations (Nkiface, Nkopaque). UPDATE-08: no zone, vlan
     or opaque; a predicate is the plain macro N = @N=1, and `bind @N = ...`
     makes the field @N opaque. *)
  | INTERFACE; n=IDENT; d=iface_dev { Nkiface.declare ~line:(line $startpos) n d }
  | b=BIND { Nkopaque.bind ~line:(line $startpos) (fst b) (snd b) }
  | PRINT; e=nk_exp { Nkcmd.Print e }
  | PRINT; s=FILENAME { Nkcmd.Prints s }
  | TIKZ; e=nk_exp { Nkcmd.Tikz e }
  | var=IDENT; TST; e=nk_exp { Decl.bind ~line:(line $startpos) var; add_macro var e; Nkcmd.Let (var,e) }
  | var=IDENT; TST; v=NUM { Decl.bind ~line:(line $startpos) var; add_constant var v; Nkcmd.VLet (var, Value.of_int v) }
  | REP; e=nk_exp { Nkcmd.Rep e }
  | SIMULATE; tag=check_tag; mr=max_rounds_opt; fs=fields_opt; p=packet_opt; e=nk_exp { Nkcmd.Simulate (tag, mr, fs, p, e) }
  | FOR; var=IDENT; IN; i_0=NUM; DOTDOT; i_n=NUM; DO; c=nkpl_cmd { Nkcmd.For (var, i_0, i_n, c) }
  (*| e=nk_exp { print_string ">> EXPR\n"; Nkcmd.Print e } *)
  ;

quant:
  | ALWAYS { Nkcmd.Always }
  | SOMETIMES { Nkcmd.Sometimes }
  ;

iface_dev:
  | { None }
  | TST; s=FILENAME { Some s }
  ;

check_tag:
  | { None }
  | s=FILENAME { Some s }
  ;

(* A NetKAT expression denoting the set of initial/final packets for
   forward/backward/simulate -- e.g. "[@dev=Router]" for a single packet
   (a Filter is as much an nk_exp as anything else), or
   "[@dev=Router + @dev=Office_Host]" to start from several sources at
   once. See Nka.forward, which turns this filter expression into the
   Sp.t (symbolic packet set) it denotes. *)
packet:
  | LBRACE; e=nk_exp; RBRACE { e }

packet_opt:
  | { None }
  | p=packet { Some p }

field_name:
  | f=IDENT { Field.get_or_assign_fid f }

(* A value in an [Explicit] diversify-field domain, e.g. the [Medical_Device]
   in "@dev=[Medical_Device,Provider_Host]" -- may be a literal NUM or a
   named constant (an IDENT, e.g. a prior "Medical_Device = 5" binding),
   resolved later against the current Env when the simulate command
   actually runs (mirroring how "@dev=Medical_Device" filters elsewhere
   defer to Env rather than resolving at parse time -- see
   Nkcmd.Dnum/Dvar). *)
dvalue:
  | v=NUM { Nkcmd.Dnum (Value.of_int v) }
  | v=IDENT { Nkcmd.Dvar v }

(* One field in a simulate command's "{...}" diversify-field list, with an
   optional mode annotation: bare "@f" and "@f=best_effort" both mean
   [Nkcmd.DBestEffort] (the same, previously-only behavior); "@f=exhaustive"
   means [Nkcmd.DExhaustive]; "@f=[v1,v2,...]" means [Nkcmd.DExplicit],
   enumerating against exactly that caller-given domain. See
   Nka.diversify_mode, which these ultimately get resolved to. *)
diversify_field:
  | f=field_name { (f, Nkcmd.DBestEffort) }
  | f=field_name; TST; BESTEFFORT { (f, Nkcmd.DBestEffort) }
  | f=field_name; TST; EXHAUSTIVE { (f, Nkcmd.DExhaustive) }
  | f=field_name; TST; LBRACE; vs=separated_list(COM, dvalue); RBRACE { (f, Nkcmd.DExplicit vs) }

fields_opt:
  | { [] }
  | LCURLY; fs=separated_list(COM, diversify_field); RCURLY { fs }

max_rounds_opt:
  | { None }
  | n=NUM { Some n }

nk_exp:
  | FWD; e=nk_exp { Nkexp.fwd e }
  | FWD; p=packet; e=nk_exp { Nkexp.Fwd(Some(p),e) }
  | BWD; e=nk_exp  { Nkexp.bwd e }
  | BWD; p=packet; e=nk_exp { Nkexp.Bwd(Some(p),e) }
  | LAMBDA; v=IDENT; ARROW; e=nk_exp { Nkexp.lambda v e }
  | FORALL; f=IDENT; e=nk_exp { Nkexp.forall (Field.get_or_assign_fid f) e }
  | EXISTS; f=IDENT; e=nk_exp { Nkexp.exists (Field.get_or_assign_fid f) e }
  | e=nk_sum { e }
  ;

nk_sum:
  (* FIX-04 addendum: one O(n log n) union of the whole chain; same value as
     the right-nested [Nkexp.union_pair r1 (r2 + ...)]. *)
  | rs=separated_nonempty_list(PLUS, nk_diff) { Nkexp.union_right rs }
  ;

nk_diff:
  | r1=nk_conj; DIFF; r2=nk_diff { Nkexp.diff r1 r2 }
  | r1=nk_conj; XOR; r2=nk_diff { Nkexp.xor r1 r2 }
  | r=nk_conj { r }
  ;

nk_conj:
  | r1=nk_seq; AND; r2=nk_conj { Nkexp.intersect_pair r1 r2 }
  | r=nk_seq { r }
  ;

nk_seq:
  | r1=nk_un; DOT; r2=nk_seq { Nkexp.seq_pair  r1 r2  }
  | r=nk_un { r }
  ;

nk_un:
  | r=nk_un; STAR { Nkexp.star r }
  | r=nk_par; m=list(nk_val) {
    match m with
    | [] -> r
    | a::more -> List.fold_left (fun acc a2 -> Nkexp.app acc a2) (Nkexp.app r a) more
  }
  ;

nk_val:
  | v=NUM { Nkexp.Num(v) }
  | c=nk_at { c }
  | LPAR; r=nk_exp; RPAR { r }
  ;

nk_par:
  | c=nk_at { c }
  | NEG; p=nk_par { Nkexp.neg p }
  | LPAR; r=nk_exp; RPAR { r }
  ;

nk_at:
  | RANGESUM; f = IDENT; v1 = NUM; DOTDOT; v2 = NUM
    { if v1 > v2 then
        Decl.fail ~line:(line $startpos) Decl.Syntax "rangesum: empty range %d..%d" v1 v2;
      Nkexp.range_filter (Field.get_or_assign_fid f) v1 v2 }
  (* Field tests go through Macro, which enforces the declarations (@iif/@oif
     names) and rejects @src6/@dst6 written as fields. *)
  | f = IDENT; TST; v = NUM { Macro.test ~line:(line $startpos) true f v }
  | f = IDENT; NTST; v = NUM { Macro.test ~line:(line $startpos) false f v }
  | f = IDENT; MOD; v = NUM { Macro.modif ~line:(line $startpos) f v }
  | f = IDENT; TST; v = IDENT { Macro.vtest ~line:(line $startpos) true f v }
  | f = IDENT; NTST; v = IDENT { Macro.vtest ~line:(line $startpos) false f v }
  | f = IDENT; MOD; v = IDENT { Macro.vmodif ~line:(line $startpos) f v }
  | v=IDENT { Nkexp.Var(v)(*(get_macro v)*) }
  | NETSRC; LPAR; a=net_arg; RPAR { Macro.net ~line:(line $startpos) Cidr.SRC a }
  | NETDST; LPAR; a=net_arg; RPAR { Macro.net ~line:(line $startpos) Cidr.DST a }
  (* FEATURE-09: log("PREFIX") / counter("NAME"), lowered by Nkannot *)
  | a=ANNOT { Nkannot.lower ~line:(line $startpos) a }
  | DUP { Nkexp.dup }
  | DROP { Nkexp.drop }
  | SKIP { Nkexp.skip }
  ;

(* UPDATE-08: netsrc(...)/netdst(...) take an IPv4 or IPv6 prefix, address
   or range of single addresses; the literal decides the family. *)
net_arg:
  | c=CIDR { Macro.V4 c }
  | c1=CIDR; DOTDOT; c2=CIDR { Macro.V4_range (c1, c2) }
  | a=HEXADDR { Macro.V6 a }
  | a=HEXADDR; DOTDOT; b=HEXADDR { Macro.V6_range (a, b) }
  ;

%%
