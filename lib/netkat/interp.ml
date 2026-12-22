open Nkcmd

type result = Success of string option * Trace.t list | Fail of string option * Trace.t list

let merge = (fun k v1 v2 -> Some(Value.S.union v1 v2))

let map_union m1 m2 = match (m1,m2) with
| (None,None) -> None
| (Some(m),None) 
| (None,Some(m))-> Some(m)
| (Some(m1),Some(m2)) -> Some(Field.M.union merge m1 m2)

let map_add m f v =
  match m with
  | None -> None
  | Some(m) ->
    let st = (match Field.M.find_opt f m with Some(s) -> s | None -> Value.S.empty) in
    Some(Field.M.add f (Value.S.add v st) m)

let json_escape s =
  let buf = Buffer.create (String.length s) in
  String.iter (fun c -> match c with
    | '"' -> Buffer.add_string buf "\\\""
    | '\\' -> Buffer.add_string buf "\\\\"
    | '\n' -> Buffer.add_string buf "\\n"
    | c -> Buffer.add_char buf c
  ) s;
  Buffer.contents buf

let result_list_to_json rl =
  let str_trace ts =
    if ts = [] then "" else
      let one_trace t =
        "["^(fst (List.fold_left (fun (acc,flag) pk -> (acc^(if flag then "" else ", ")^(Pk.to_json pk), false)) ("",true) t))^"]" in
      ", \"traces\":["^(String.concat ", " (List.map one_trace ts))^"]"
  in
  let str_name name =
    (Option.fold ~none:"" ~some:(fun s -> ", \"name\":\""^(json_escape s)^"\"") name) in
  let item r = match r with
  | Success(name,t) -> Printf.sprintf "{\"result\":\"SUCCESS\"%s%s}" (str_name name) (str_trace t)
  | Fail(name,t) ->
    Printf.sprintf "{\"result\":\"FAIL\"%s%s}" (str_name name) (str_trace t)
  in
  "[\n"^(fst (List.fold_left (fun (acc,flag) r -> (acc^(if flag then "" else ",\n")^(item r), false)) ("",true) rl))^"\n]"

let printf out fmt =
  Printf.ksprintf out fmt 

let expect_nk v = match v with
| Env.Expr(e) -> e
| _ -> failwith (Printf.sprintf "unexpected closure: %s" "<closure>") (* TODO XXX - more contextual error message needed *)

(* FEATURE-09: what netkat's own commands see of a value: its NetKAT
   meaning, with log/counter annotations erased (Nkannot). *)
let meaning v = Nkannot.erase (expect_nk v)

let rec eval ((env: Env.t), (m: Value.S.t Field.M.t option)) (e: Nkexp.t) : (Env.nk_val * Value.S.t Field.M.t option) =
  (*printf "EVAL: %s\n" (Nkexp.to_string e);
  printf "   env: %s\n" (Env.to_string env);*)
  flush stdout;
    match e with
    | Nkexp.Num i  -> (Env.Num(Value.of_int i), m)
    | Nkexp.Drop  -> (Env.Expr(Nk.Drop), m)
    | Nkexp.Skip -> (Env.Expr(Nk.Skip), m)
    | Nkexp.Dup -> (Env.Expr(Nk.dup), m)
    | Nkexp.Seq el ->
      let (l1,l2) = List.split (List.map (eval (env,m)) el) in
      let m2 = List.fold_left (fun acc m' -> map_union m' acc) m l2 in
      (Env.Expr(l1 |> List.map expect_nk |> Nk.seq),m2)
    | Nkexp.Union el ->
      let (l1,l2) = List.split (List.map (eval (env,m)) el) in
      let m2 = List.fold_left (fun acc m' -> map_union m' acc) m l2 in
      (Env.Expr(l1 |> List.map expect_nk |> Nk.union),m2)
    | Nkexp.Intersect el ->
      let (l1,l2) = List.split (List.map (eval (env,m)) el) in
      let m2 = List.fold_left (fun acc m' -> map_union m' acc) m l2 in
      let l1 = List.map expect_nk l1 in
      Nkannot.check_operands "&" l1;
      (Env.Expr(Nk.intersect l1),m2)
    | Nkexp.Star e ->
      let l = eval (env,m) e in
      (Env.Expr(fst l |> expect_nk |> Nk.star), snd l)
    | Nkexp.Neg e ->
      let l = eval (env,m) e in
      let e' = fst l |> expect_nk in
      Nkannot.check_operands "~" [ e' ];
      (Env.Expr(Nk.neg e'), snd l)
    | Nkexp.Filter (b,f,v) -> (Env.Expr(Nk.filter b f v), map_add m f v)
    | Nkexp.VFilter (b,f,var) ->
      let v = (Env.lookup_val env var |> expect_val) in
      (Env.Expr(Nk.filter b f v), map_add m f v)
    | Nkexp.Mod (f,v) -> (Env.Expr(Nk.modif f v), map_add m f v)
    | Nkexp.VMod (f,var) ->
      let v = (Env.lookup_val env var |> expect_val) in
      (Env.Expr(Nk.modif f v), map_add m f v)
    | Nkexp.Var x -> (Env.lookup_val env x, m (* <- is this right? *))
    | Nkexp.Xor (e1,e2) ->
      let l1 = eval (env,m) e1 in
      let l2 = eval (env,snd l1) e2 in
      Nkannot.check_operands "^" [ expect_nk (fst l1); expect_nk (fst l2) ];
      (Env.Expr(Nk.xor (fst l1 |> expect_nk) (fst l2 |> expect_nk)), snd l2)
    | Nkexp.Diff (e1,e2) ->
      let l1 = eval (env,m) e1 in
      let l2 = eval (env,snd l1) e2 in
      Nkannot.check_operands "-" [ expect_nk (fst l1); expect_nk (fst l2) ];
      (Env.Expr(Nk.diff (fst l1 |> expect_nk) (fst l2 |> expect_nk)), snd l2)
    | Nkexp.Fwd (None,e) ->
      let l = eval (env,m) e in
      (Env.Expr(Nka.forward (fst l |> meaning) |> Sp.to_exp), snd l)
    | Nkexp.Fwd (Some(p),e) ->
      let lp = eval (env,m) p in
      let l = eval (env, snd lp) e in
      (Env.Expr(Nka.forward_init (fst l |> meaning) (Nka.forward (fst lp |> meaning)) |> Sp.to_exp), snd l)
    | Nkexp.Bwd (None,e) ->
      let l = eval (env,m) e in
      (Env.Expr(Nka.backward (fst l |> meaning) |> Sp.to_exp), snd l)
    | Nkexp.Bwd (Some(p),e) ->
      let lp = eval (env,m) p in
      let l = eval (env, snd lp) e in
      (Env.Expr(Nka.backward_final (fst l |> meaning) (Nka.forward (fst lp |> meaning)) |> Sp.to_exp), snd l)
    (* FEATURE-11: quantification over a field's values, on packet sets
       (Quant; KATch [1] Appendix B). Annotations are rejected, as under ~. *)
    | Nkexp.Forall (f,e) ->
      let l = eval (env,m) e in
      let e' = fst l |> expect_nk in
      Nkannot.check_operands "forall" [ e' ];
      (Env.Expr(Quant.forall f e'), snd l)
    | Nkexp.Exists (f,e) ->
      let l = eval (env,m) e in
      let e' = fst l |> expect_nk in
      Nkannot.check_operands "exists" [ e' ];
      (Env.Expr(Quant.exists f e'), snd l)
    | Nkexp.Lambda (s,e) -> (Closure(env,s,e), m)
    | Nkexp.App(e1,e2) ->
      let (v1,m1) = eval (env,m) e1 in (
        match v1 with
        | Closure(env',s,body) ->
          let (v2,m2) = eval (env,m1) e2 in
          let env'' = Env.bind_val env' s v2 in
          eval (env'',m2) body
        | _ -> failwith (Printf.sprintf "expected first argument to evaluate to closure: %s" (Nkexp.to_string e))
      )
      (*printf "env: %s\n" (Env.to_string env2);*)
      (*printf "EVAL APP: %s --> %s\n" (Nkexp.to_string e) (Nk.to_string result);*)

(* UPDATE-07: a precondition a backend conjoins in front of both sides of
   every check ([load_file ~assume]): given the fields the two evaluated
   sides name, a test [g] (or [None]: no precondition), and the check
   decides [g . A op g . B]. A test restricts the input packets and nothing
   else, so the check then holds iff A and B agree on every packet [g]
   accepts. nktables passes [Family.well_formed]: one address family per
   packet, every field in its domain. FIX-07: the hook gets every field the
   sides name with the constants they use, not only the fields, so a
   domain can be enforced by excluding the named values outside it. *)
let assumption : (Value.S.t Field.M.t -> Nk.t option) option ref = ref None

let assume e1 e2 =
  match !assumption with
  | None -> (e1, e2)
  | Some wf ->
    let vals =
      Field.M.union (fun _ a b -> Some (Value.S.union a b))
        (Nk.get_field_vals e1) (Nk.get_field_vals e2) in
    (match wf vals with
     | None -> (e1, e2)
     | Some g -> (Nk.seq [ g; e1 ], Nk.seq [ g; e2 ]))

(* FIX-08 (nktables B6): what an opaque predicate's construct implies about
   the packet ([load_file ~implied]): given the binding's text, a test
   @f=v that holds whenever the predicate does (a lookup in a set of IPv4
   addresses implies @nfproto=4). Checks then read the predicate [@x=1] as
   [@f=v . @x=1] and [@x!=1] as its complement [@f!=v + @x!=1], so the
   predicate is false, not free, on every other packet. *)
let implication : (string -> (Field.t * Value.t) option) option ref = ref None

let apply_implied (e : Nk.t) : Nk.t =
  match !implication with
  | None -> e
  | Some implied ->
    let known =
      List.filter_map (fun n ->
          Option.bind (Nkopaque.binding n) (fun (_, text) ->
              Option.map (fun t -> (Field.get_or_assign_fid ("@" ^ n), t)) (implied text)))
        (Nkopaque.names ()) in
    let rec go = function
      | (Nk.Drop | Nk.Skip | Nk.Dup | Nk.Mod _) as e -> e
      | Nk.Filter (pos, x, _) as e ->
        (match List.assoc_opt x known with
         | None -> e
         | Some (f, v) ->
           if pos then Nk.seq [ Nk.filter true f v; e ]
           else Nk.union [ Nk.filter false f v; e ])
      | Nk.Seq l -> Nk.seq (List.map go l)
      | Nk.Union l -> Nk.union (List.map go l)
      | Nk.Intersect l -> Nk.intersect (List.map go l)
      | Nk.Star e -> Nk.star (go e)
      | Nk.Diff (a, b) -> Nk.diff (go a) (go b)
      | Nk.Xor (a, b) -> Nk.xor (go a) (go b)
    in
    if known = [] then e else go e

(* UPDATE-04: a parse error prints and exits, except under [load_file],
   which turns it into Decl.Error (Syntax, _) so a caller (nktables) can
   report it. *)
let exit_on_parse_error = ref true

let parse_error out lexbuf =
  let (x,_) = Sedlexing.lexing_positions lexbuf in
  let msg = Printf.sprintf "Parse error: %s (%d:%d)" (Sedlexing.Utf8.lexeme lexbuf) x.pos_lnum (x.pos_cnum - x.pos_bol) in
  if !exit_on_parse_error then (printf out "%s\n" msg; exit 1)
  else raise (Decl.Error (Decl.Syntax, msg))

(* FIX-05: runs a parser over [lexbuf]. A menhir error, a lexer or other
   syntax error (Decl.Error (Syntax, _), or Address from a malformed IPv4
   literal) and any Failure raised while parsing are all reported the same
   way: printed with exit 1 for the CLI, raised as Decl.Error under
   [load_file]. Other Decl.Error kinds propagate unchanged. *)
let run_parser out lexbuf (parse : unit -> 'a) : 'a =
  let report kind msg =
    if !exit_on_parse_error then (printf out "Parse error: %s\n" msg; exit 1)
    else raise (Decl.Error (kind, msg)) in
  try parse () with
  | Nkpl_parser.Error _ -> parse_error out lexbuf
  | Decl.Error ((Decl.Syntax | Decl.Address) as k, msg) when !exit_on_parse_error -> report k msg
  | Failure m ->
      let (x, _) = Sedlexing.lexing_positions lexbuf in
      report Decl.Syntax (Printf.sprintf "line %d: %s" x.pos_lnum m)

(* UPDATE-04: the declaration tables (Decl, Nkiface, Nkopaque) start empty
   for each top-level file. *)
let reset_declarations () =
  Decl.reset ();
  Nkiface.reset ();
  Nkopaque.reset ();
  Nkannot.reset ()

let rec parse_file_with_env out (env: Env.t) (fn: string) : Nkcmd.t list =
  In_channel.with_open_text fn (fun f ->
    let lexbuf = Sedlexing.Utf8.from_channel f in
    let lexer  = Sedlexing.with_tokenizer (Nkpl_lexer.token (Nkpl_lexer.fresh_state ())) lexbuf in
    let parser = MenhirLib.Convert.Simplified.traditional2revised Nkpl_parser.nkpl_file in
    run_parser out lexbuf (fun () -> parser lexer)
  )

and parse_string out (env: Env.t) (s: string) : Nkcmd.t option =
  let lexbuf = Sedlexing.Utf8.from_string s in
  let lexer  = Sedlexing.with_tokenizer (Nkpl_lexer.token (Nkpl_lexer.fresh_state ())) lexbuf in
  let parser = MenhirLib.Convert.Simplified.traditional2revised Nkpl_parser.single_cmd in
  run_parser out lexbuf (fun () -> parser lexer)

and parse_file out (fn: string) : Nkcmd.t list =
  parse_file_with_env out Env.empty fn

let rec interp_cmds_with_env out ((env: Env.t), (m: Value.S.t Field.M.t option)) (bn: string) (cmds: Nkcmd.t list) : (Nkcmd.t list * (Env.t * Value.S.t Field.M.t option) * result list) =
  let ((env,m), res) = List.fold_left (fun ((env,m),res) e -> let ((env2,m2),res2) = interp out bn (env,m) e in ((env2,m2),(res@res2))) ((env,m),[]) cmds in
  (cmds, (env,m), res)

and interp_file_with_env out ((env: Env.t), (m: Value.S.t Field.M.t option)) (fn: string) : (string * (Nkcmd.t list * (Env.t * Value.S.t Field.M.t option) * result list)) =
  let cmds = parse_file_with_env out env fn in
  let bn = match String.rindex_opt fn '/' with
           | None -> ""
           | Some i -> String.sub fn 0 (i+1) in
  (bn, interp_cmds_with_env out (env,m) bn cmds)

and interp_string out ((env: Env.t), (m: Value.S.t Field.M.t option)) (s: string) =
  let c = parse_string out env s in
  match c with
    | None -> ((env,m),[])
    | Some cmd -> interp out "" (env,m) cmd

and interp_file out (fn: string) : (Nkcmd.t list * (Env.t * Value.S.t Field.M.t option) * result list) =
  reset_declarations ();
  snd (interp_file_with_env out (Env.empty,None (*TODO - is this right?*)) fn)

and parse_program_string out (env: Env.t) (s: string) : Nkcmd.t list =
  let lexbuf = Sedlexing.Utf8.from_string s in
  let lexer  = Sedlexing.with_tokenizer (Nkpl_lexer.token (Nkpl_lexer.fresh_state ())) lexbuf in
  let parser = MenhirLib.Convert.Simplified.traditional2revised Nkpl_parser.nkpl_file in
  run_parser out lexbuf (fun () -> parser lexer)

and interp_program_string out ((env: Env.t), (m: Value.S.t Field.M.t option)) (s: string) : (Nkcmd.t list * (Env.t * Value.S.t Field.M.t option) * result list) =
  let cmds = parse_program_string out env s in
  interp_cmds_with_env out (env,m) "" cmds

and interp out (bn: string) ((env: Env.t), (m: Value.S.t Field.M.t option)) (c: t) : ((Env.t * Value.S.t Field.M.t option) * result list ) =
  match c with
  | Import s ->
    let (_,(env,m),res) = snd (interp_file_with_env out (env,m) (bn ^ s)) in
    ((env,m),res)
  | Check (name, b, e1, e2) ->
    (match opaque_deps env c with
     | [] -> ()
     | deps ->
       let label = match name with Some u -> Printf.sprintf " [%s]" u | None -> "" in
       Decl.fail Decl.Check_mode
         "check%s depends on the opaque predicate%s %s; state a mode: `check always ...` \
          (holds for every value) or `check sometimes ...` (for some value)"
         label (if List.length deps > 1 then "s" else "")
         (String.concat ", " (List.map Nkopaque.pname deps)));
    decide_check out (env,m) name b e1 e2
  | QCheck (q, name, b, e1, e2) -> decide_qcheck out (env,m) c q name b e1 e2
  | Declare _ -> ((env,m),[])
  | Prints s -> Printf.printf "%s\n%!" s; ((env,m),[])
  | Print e ->
    (* this overwrites an environment variable *)
    (*let env = Env.bind_val env "foobar" (Env.Expr(Nk.skip)) in*)
    (*let e' = eval env e |> expect_nk in
    let init = Nkpl_parser_utils.exp_of_string "@a=3" in (
      match init with
      | Some(ex) ->*)
        let l = eval (env,m) e in
        printf out "%s\n%!" (fst l |> meaning |> Nk.to_string);
        (*let ex2 = eval env ex |> expect_nk in
        let ei = Nka.forward ex2 in
        let x = Nka.forward_init e' ei in
        printf out "forward: %s\n%!" (Sp.to_string x);
        printf out "backward: %s\n%!" (Sp.to_string (Nka.backward_final e' ei));*)
        ((env,snd l), [])
      (*| None ->
        env
    )*)
  | Tikz e ->
    let l = eval (env,m) e in
    printf out "%s\n%!" (fst l |> meaning |> Deriv.e |> Spp.tikz); ((env,snd l),[])
  | Let (s, e) ->
    (*printf out ">> LET %s = %s\n" s (Nkexp.to_string e);*)
    let l = eval (env,m) e in
    ((Env.bind_val env s (fst l), snd l), [])
  | VLet (s, v) ->
    ((Env.bind_val env s (Env.Num(v)), m), [])
  | Rep e ->
      let l = (eval (env,m) e) in
      let a = fst l |> meaning |> Nka.autom in
      let () = Nka.rep a (Nkannot.packet_fields (Field.get_fields ())) |> Trace.to_string |> printf out "%s\n%!" in
      ((env, snd l), [])
  | Simulate (name, mr, fs, pkt, e) ->
      let field_set_of nk = Field.M.fold (fun f _ acc -> Field.S.add f acc) (Nk.get_field_vals nk) Field.S.empty in
      let (init, pkt_fields, m1) = match pkt with
        | None -> (Sp.skip, Field.S.empty, m)
        | Some p ->
          let lp = eval (env,m) p in
          let p_nk = fst lp |> meaning in
          (Nka.forward p_nk, field_set_of p_nk, snd lp)
      in
      let l = (eval (env,m1) e) in
      let net_nk = fst l |> meaning in
      let a = Nka.autom net_nk in
      (* Resolves each field's syntax-level dmode (bare "@f"/"@f=best_effort",
         "@f=exhaustive", or "@f=[v1,v2,...]") into an actual
         Nka.diversify_mode -- a [DExplicit]'s values may be named constants
         (Dvar), which can only be resolved now, against the current [env],
         not at parse time. *)
      let resolve_dvalue = function
        | Dnum v -> v
        | Dvar s -> Env.lookup_val env s |> expect_val
      in
      let resolve_dmode = function
        | DBestEffort -> Nka.BestEffort
        | DExhaustive -> Nka.Exhaustive
        | DExplicit vs -> Nka.Explicit (Value.S.of_list (List.map resolve_dvalue vs))
      in
      let diversify = List.fold_left (fun m (f, dm) -> Field.M.add f (resolve_dmode dm) m) Field.M.empty fs in
      (* Scoped to exactly the fields this simulate command can actually
         reference -- "net_nk"/"pkt"'s own already-evaluated Nk.t (via
         Nk.get_field_vals, which needs no Env at all: an Nk.t's
         Filter/Mod always carry a literal, already-resolved value, never
         a named constant still waiting on one), plus the diversify list's
         own fields directly -- not Field.get_fields () (every field ever
         registered anywhere in the whole process). simulate_init's own
         representative-packet materialization/dedup is sensitive to
         exactly which fields it's given, so an unrelated field registered
         elsewhere in the same process (e.g. by a wholly separate
         check/spec) would silently perturb this simulate's own
         distinct-trace count. *)
      let fs_fields = List.fold_left (fun acc (f,_) -> Field.S.add f acc) Field.S.empty fs in
      let relevant_fields = Field.S.union (field_set_of net_nk) (Field.S.union pkt_fields fs_fields) in
      let traces = match mr with
        | None -> Nka.simulate_init a init diversify relevant_fields
        | Some n -> Nka.simulate_init ~max_rounds:n a init diversify relevant_fields in
      printf out "## Simulated %d trace(s)\n%!" (List.length traces);
      List.iteri (fun i t -> printf out "--- trace %d ---\n%s\n%!" (i+1) (Trace.to_string t)) traces;
      ((env, snd l), [Success(name, traces)])
  | For (v, i_0, i_n, cmd) ->
      let indexes = List.init (i_n - i_0 + 1) (fun i -> i_0 + i) in
      List.fold_left (fun ((env,m),res) i ->
        let env' = Env.bind_val env v (Env.Num(Value.of_int i)) in
        let ((env'',m''),res2) = interp out bn (env',m) cmd in
        ((env'',m''), res@res2)
      ) ((env,m),[]) indexes

(* [guard]: a test in front of both sides, on the opaque fields themselves
   (FIX-08: [apply_implied] does not reinterpret it). *)
and decide_check ?(guard = Nk.Skip) out ((env: Env.t), (m: Value.S.t Field.M.t option)) name b e1 e2 =
                         let start = Unix.gettimeofday () in
                         let l1 = eval (env,m) e1 in
                         let l2 = eval (env,snd l1) e2 in
                         let side l = Nk.seq [ guard; fst l |> meaning |> apply_implied ] in
                         let e1' = side l1 in
                         let e2' = side l2 in
                         let e1', e2' = assume e1' e2' in
                         (*printf out ">> CHECKING: %s == %s\n" (Nk.to_string e1') (Nk.to_string e2');*)
                         let a1 = Nka.autom e1' in
                         let a2 = Nka.autom e2' in
                         (* let () = printf out "Autom a1:\n%s\n-----\n%!" (Nka.to_string a1) in *)
                         (* let () = printf out "Autom a2:\n%s\n-----\n%!" (Nka.to_string a2) in *)
                         let sgn = if b then "≡" else "≢" in
                         let res = Nka.xor_rep a1 a2 (Nkannot.packet_fields (Field.get_fields ())) in
                         let stop = Unix.gettimeofday () in
                         (*
                         (* Alternative forms of the bisim check: *)
                         let res = Sp.eq (Nka.forward (Nk.xor e1' e2')) Sp.drop in
                         let res = Nka.bisim a1 a2 in
                         *)
                         (*
                         let () = match res,res',res'' with
                         | None,true,true
                         | Some _,false,false -> ()
                         | _ ->
                             let () = match res with
                             | None -> printf out "None "
                             | Some _ -> printf out "Some " in
                             (* let () = printf out "%b\n"  res' in *)
                             let () = printf out "%b %b\n"  res' res'' in
                             let () = printf out "exps: %s ≡ %s\n"
                                (Nk.to_string e1') (Nk.to_string e2') in
                             let () = printf out "forward of e1-e2: %s\n"
                                (Sp.to_string (Nka.forward (Nk.diff e1' e2'))) in
                             let () = printf out "forward of e2-e1: %s\n"
                                (Sp.to_string (Nka.forward (Nk.diff e2' e1'))) in
                             let () = printf out "forward of ⊕: %s\n"
                                (Sp.to_string (Nka.forward (Nk.xor e1' e2'))) in
                             let () = printf out "nka of e1: %s\n"
                                (Nka.to_string (Nka.autom e1')) in
                             let () = printf out "nka of e2: %s\n"
                                (Nka.to_string (Nka.autom e2')) in
                             let () = printf out "nka of e1-e2: %s\n"
                                (Nka.to_string (Nka.autom (Nk.diff e1' e2'))) in
                             let () = printf out "nka of e2-e1: %s\n"
                                (Nka.to_string (Nka.autom (Nk.diff e2' e1'))) in
                             let () = printf out "nka of e1⊕e2: %s\n"
                                (Nka.to_string (Nka.autom (Nk.xor e1' e2'))) in
                             failwith "mismatched bisim results!" in
                         *)
                         let str_name name = match name with Some(nm) -> Printf.sprintf " [%s]" nm | _ -> "" in
                         ((env,snd l2), 
                         match b, res with
                         | true, None -> 
                           printf out "## *** Check \u{001b}[32mSUCCESS!\u{001b}[0m%s *** (%s %s %s) time: %fs\n%!"
                            (str_name name)
                            (Nkexp.to_string e1) sgn (Nkexp.to_string e2) (stop -. start);
                           [Success(name,[])]
                         | false, Some cex ->
                           printf out "## *** Check \u{001b}[32mSUCCESS!\u{001b}[0m%s *** (%s %s %s) time: %fs\n%!"
                             (str_name name)
                             (Nkexp.to_string e1) sgn (Nkexp.to_string e2) (stop -. start);
                           printf out "Witness trace:\n%s\n%!" (Trace.to_string cex);
                           [Success(name,[cex])]
                         | true, Some cex ->
                              printf out "## >>> Check \u{001b}[31mFAILED.\u{001b}[0m%s <<< (expected: %s %s %s)\n%!"
                                (str_name name)
                                (Nkexp.to_string e1) sgn (Nkexp.to_string e2);
                              printf out "Counterexample trace:\n%s\n%!" (Trace.to_string cex);
                              [Fail(name,[cex])]
                         | false, None ->
                            printf out  "## >>> Check \u{001b}[31mFAILED.\u{001b}[0m%s <<< (expected: %s %s %s)\n%!"
                              (str_name name)
                              (Nkexp.to_string e1) sgn (Nkexp.to_string e2);
                            [Fail(name,[])]
                         )

(* UPDATE-04 (was nktables' FEATURE-05 front end): the opaque fields a
   command depends on. *)
and opaque_deps env c =
  match Nkopaque.fields () with
  | [] -> []
  | opq ->
    let fields = Nkcmd.get_field_vals env c in
    List.filter (fun f -> Field.M.mem f fields) opq

(* [check always|sometimes A op B] over the k opaque predicates it depends
   on: the 2^k checks [g . A op g . B], one per assignment g (@x=1 or
   @x!=1 each). [always] holds iff all pass (stops at the first failure),
   [sometimes] iff one passes (stops at the first success); that slice
   decides and its trace is shown. Exact because nothing modifies @x and it
   is tested only as @x=1 (checked below on the evaluated sides). *)
and decide_qcheck out ((env, m) as st) c q name b e1 e2 =
  let label = match name with Some u -> Printf.sprintf " [%s]" u | None -> "" in
  match opaque_deps env c with
  | [] -> decide_check out st name b e1 e2
  | deps ->
    let opq = Nkopaque.fields () in
    List.iter (fun e ->
        match Nkopaque.misuse opq (fst (eval (env, m) e) |> expect_nk) with
        | Some msg -> Decl.fail Decl.Opaque_use "%s" msg
        | None -> ()) [ e1; e2 ];
    let pname = Nkopaque.pname in
    let rec assignments = function
      | [] -> [ [] ]
      | f :: r -> List.concat_map (fun a -> [ (f, true) :: a; (f, false) :: a ]) (assignments r)
    in
    let show a = String.concat ", " (List.map (fun (f, v) -> (if v then "" else "~") ^ pname f) a) in
    let slice a =
      let guard = Nk.seq (List.map (fun (f, v) -> Nk.filter v f (Value.of_int 1)) a) in
      let st', res = decide_check ~guard ignore st None b e1 e2 in
      (st', a, List.hd res)
    in
    let ok = function Success _ -> true | Fail _ -> false in
    let always = q = Nkcmd.Always in
    let start = Unix.gettimeofday () in
    let rec run first = function
      | [] -> (true, first)
      | a :: rest ->
        let ((_, _, r) as s) = slice a in
        let first = match first with None -> Some s | f -> f in
        if ok r = always then run first rest else (false, Some s)
    in
    let all_ran, decided = run None (assignments deps) in
    let st', a, r = Option.get decided in
    let passed = if always then all_ran else not all_ran in
    let sgn = if b then "≡" else "≢" in
    let what =
      Printf.sprintf "%s %s %s %s" (if always then "always" else "sometimes")
        (Nkexp.to_string e1) sgn (Nkexp.to_string e2)
    in
    let time = Unix.gettimeofday () -. start in
    if passed then
      printf out "## *** Check \027[32mSUCCESS!\027[0m%s *** (%s) time: %fs\n%!" label what time
    else printf out "## >>> Check \027[31mFAILED.\027[0m%s <<< (expected: %s)\n%!" label what;
    let trace = match r with Success (_, t) | Fail (_, t) -> t in
    let names = String.concat ", " (List.map pname deps) in
    printf out "%s\n%!"
      (match always, passed with
       | true, true -> "  holds for every value of " ^ names
       | true, false -> "  fails when " ^ show a
       | false, true -> "  holds when " ^ show a
       | false, false -> "  fails for every value of " ^ names);
    (match trace, r with
     | t :: _, Success _ -> printf out "Witness trace:\n%s\n%!" (Trace.to_string t)
     | t :: _, Fail _ -> printf out "Counterexample trace:\n%s\n%!" (Trace.to_string t)
     | [], _ -> ());
    (st', [ (if passed then Success (name, trace) else Fail (name, trace)) ])

(* UPDATE-04: runs a top-level file for a backend: fresh declaration tables,
   imports resolved next to [fn], and every netkat error (syntax,
   declarations, check modes) returned instead of printed or raised. *)
let load_file ?assume ?implied out (fn : string) : (Env.t * result list, Decl.kind * string) Stdlib.result =
  reset_declarations ();
  let saved = !exit_on_parse_error and saved_assumption = !assumption
  and saved_implication = !implication in
  exit_on_parse_error := false;
  assumption := assume;
  implication := implied;
  Fun.protect ~finally:(fun () -> exit_on_parse_error := saved; assumption := saved_assumption;
      implication := saved_implication) (fun () ->
      try
        let _, (_, (env, _), res) = interp_file_with_env out (Env.empty, None) fn in
        Ok (env, res)
      with
      | Decl.Error (k, msg) -> Error (k, msg)
      (* FIX-05: a missing or unreadable file or import *)
      | Sys_error msg -> Error (Decl.Syntax, msg))
