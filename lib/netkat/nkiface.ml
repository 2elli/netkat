(* UPDATE-04 (was nktables' FEATURE-03 front end): interface declarations.

     interface lan                 ->  lan = 1      (kernel name "lan")
     interface guest = "eth0.20"   ->  guest = 2

   Interfaces are numbered 1..n in declaration order; the name is a netkat
   constant for its number, so @iif=lan is a VFilter resolved through the
   environment. The table is metadata for backends (nktables reads the
   kernel names). UPDATE-08: zones and VLANs are gone; a set of interfaces
   is a plain macro, [inside = @iif=lan + @iif=guest], and a VLAN
   sub-interface is an interface like any other. *)

type iface = { name : string; ifname : string }

let ifaces : iface list ref = ref [] (* newest first *)

let reset () = ifaces := []

let interfaces () = List.rev_map (fun i -> (i.name, i.ifname)) !ifaces
let declared n = List.exists (fun i -> i.name = n) !ifaces

let err ~line fmt = Decl.fail ~line Decl.Interface fmt

(* Linux interface names: at most 15 bytes (IFNAMSIZ - 1). *)
let valid_ifname s =
  let n = String.length s in
  n >= 1 && n <= 15
  && String.for_all
       (function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '.' | '-' -> true | _ -> false)
       s

(* [interface NAME [= "IFNAME"]]: the command it lowers to. *)
let declare ~line (name : string) (ifname : string option) : Nkcmd.t =
  let ifname = Option.value ifname ~default:name in
  if not (Decl.valid_name name) then
    err ~line "%S cannot name an interface (letters, digits and _, not a keyword)" name;
  if not (valid_ifname ifname) then
    err ~line "%S is not a valid interface name (1-15 of A-Z a-z 0-9 _ . -)" ifname;
  if ifname = "lo" then
    err ~line "the loopback interface is always accepted and cannot be declared";
  Decl.claim ~line name;
  if List.exists (fun i -> i.ifname = ifname) !ifaces then
    err ~line "interface %S is declared twice" ifname;
  ifaces := { name; ifname } :: !ifaces;
  Nkcmd.VLet (name, Value.of_int (List.length !ifaces))

(* ---- field uses ---- *)

let is_iface_field f = f = "@iif" || f = "@oif"

(* [f=NAME], [f!=NAME], [f<-NAME] on @iif/@oif: NAME must be declared.
   Numbers are checked against the declarations by the backend. *)
let check_name ~line ~field n =
  if not (declared n) then err ~line "%s uses %s, which is not a declared interface" field n
