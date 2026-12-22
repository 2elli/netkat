(** The module for interpreting nkpl commands from strings. *)

type result = Success of string option * Trace.t list | Fail of string option * Trace.t list

(** Parse a string as a nkpl program. *)
val parse_string : (string -> unit) -> Env.t -> string -> Nkcmd.t option

(** Opens a file by its filename and parses the contents. *)
val parse_file : (string -> unit) -> string -> Nkcmd.t list

(** Interprets / executes the nkpl command. *)
val interp : (string -> unit) -> string -> (Env.t * Value.S.t Field.M.t option) -> Nkcmd.t -> ((Env.t * Value.S.t Field.M.t option) * result list)

(** Interprets a string as a nkpl program. *)
val interp_string : (string -> unit) -> (Env.t * Value.S.t Field.M.t option) -> string -> ((Env.t * Value.S.t Field.M.t option) * result list)

(** Opens a file by its filename and interprets the contents; returns the resulting [Env.t]. *)
val interp_file : (string -> unit) -> string -> (Nkcmd.t list * (Env.t * Value.S.t Field.M.t option) * result list)

(** Parse a string as a full nkpl program (multiple commands), as opposed to [parse_string]
    which only accepts a single command. *)
val parse_program_string : (string -> unit) -> Env.t -> string -> Nkcmd.t list

(** Interprets a string as a full nkpl program (multiple commands), as opposed to [interp_string]
    which only accepts a single command. *)
val interp_program_string : (string -> unit) -> (Env.t * Value.S.t Field.M.t option) -> string -> (Nkcmd.t list * (Env.t * Value.S.t Field.M.t option) * result list)
val interp_cmds_with_env : (string -> unit) -> (Env.t * Value.S.t Field.M.t option) -> string -> Nkcmd.t list -> (Nkcmd.t list * (Env.t * Value.S.t Field.M.t option) * result list)
val interp_file_with_env : (string -> unit) -> (Env.t * Value.S.t Field.M.t option) -> string -> (string * (Nkcmd.t list * (Env.t * Value.S.t Field.M.t option) * result list))

val result_list_to_json : result list -> string

(** UPDATE-04: clears the declaration tables (Decl, Nkiface, Nkopaque);
    [interp_file] and [load_file] do this first. *)
val reset_declarations : unit -> unit

(** UPDATE-04: interprets a top-level file with fresh declaration tables and
    returns its environment and check results, or the first netkat error
    (a syntax error, a declaration error, a check over an opaque predicate
    without a mode) instead of printing it and exiting. Backends read the
    declarations from Nkiface and Nkopaque afterwards. *)
val load_file :
  ?assume:(Value.S.t Field.M.t -> Nk.t option) ->
  ?implied:(string -> (Field.t * Value.t) option) ->
  (string -> unit) -> string -> (Env.t * result list, Decl.kind * string) Stdlib.result
(** UPDATE-07: [assume vals], when it returns [Some g], is a test
    conjoined in front of both sides of every check of the file (plain,
    [always]/[sometimes], inside [for] and imported files); [vals] maps
    each field the two evaluated sides name to the constants they test or
    assign (FIX-07: with the values, a field's domain can be enforced
    cheaply). The checks then range over the
    packets [g] accepts. nktables passes [Family.well_formed].

    FIX-08: [implied text], when it returns [Some (f, v)], says that an
    opaque predicate bound to [text] holds only on packets with [f = v]
    (a lookup in a set of IPv4 addresses, only on IPv4 packets). Checks
    take the predicate as false on every other packet. *)
