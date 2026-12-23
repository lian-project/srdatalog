(* Length-prefixed lists from crossing_tests.rs. Input is generated locally;
   all extracted naturals fit a machine integer on these fixtures. *)
let compare line =
  let fields = ref (String.split_on_char ' ' line) in
  let next () = match !fields with
    | x :: tail -> fields := tail; int_of_string x
    | [] -> failwith "missing field" in
  let read f = List.init (next ()) (fun _ -> f ()) in
  let ids () = read next in
  let rules = read (fun () -> let premises = ids () in premises, ids ()) in
  let seed = ids () in
  let drivers = ids () in
  let tag = next () in
  let reference = Horn.schedule rules drivers seed in
  if Horn.solve rules drivers seed <> reference then failwith ("Agenda mismatch: " ^ line);
  let agrees = match tag, reference with
    | 0, Horn.Done (expected, _, remaining) ->
        let trace = ids () in
        let known = ids () in
        trace = expected && List.length trace + List.length remaining = List.length rules
        && Horn.check rules seed trace known
    | 1, Horn.Blocked (driver, premise) ->
        let d = next () in let x = next () in d = driver && x = premise
    | _ -> false in
  if not agrees || !fields <> [] then failwith ("Horn mismatch: " ^ line)

let () =
  let rec loop count = match read_line () with
    | line -> compare line; loop (count + 1)
    | exception End_of_file ->
        if count < 65536 then failwith "incomplete Horn comparison";
        Printf.printf "%d Rust / extracted Horn schedules agree\n" count
  in loop 0
