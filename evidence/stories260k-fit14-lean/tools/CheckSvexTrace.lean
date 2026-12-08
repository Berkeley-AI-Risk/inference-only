import Stories260k.SvexVerify

open Stories260k.SvexSem Stories260k.SvexVerify

private def splitValue (line : String) : IO (String × FourVec) :=
  match (line.splitOn " ").reverse with
  | lower :: upper :: key =>
    match upper.toInt?, lower.toInt? with
    | some u, some l => pure (String.intercalate " " key.reverse, ⟨u, l⟩)
    | _, _ => throw (IO.userError "malformed four-state value")
  | _ => throw (IO.userError "malformed trace row")

private def checkSection (lines : Array String) (start : Nat) (name : String)
    (keys : Array (String × Nat)) (values : Array FourVec) : IO Nat := do
  unless lines[start]? == some s!"{name} {keys.size}" do
    throw (IO.userError s!"bad section {start}, expected {name} {keys.size}")
  for k in [:keys.size] do
    let key := keys[k]!.1
    let (observedKey, expected) ← splitValue lines[start + 1 + k]!
    let printedKey := if name == "SEQ" then key else "\"" ++ key ++ "\""
    unless observedKey == printedKey do
      throw (IO.userError s!"unexpected {name} key {observedKey}, expected {key}")
    let observed := values.getD keys[k]!.2 FourVec.x
    unless observed == expected do
      throw (IO.userError s!"{name} {key}: expected {repr expected}, got {repr observed}")
  return start + 1 + keys.size

def main (args : List String) : IO Unit := do
  let [dag, reference] := args | throw (IO.userError "expected DAG and ACL2 trace paths")
  let bytes ← IO.FS.readBinFile dag
  let .ok m := parseSvexMachineBytes bytes | throw (IO.userError "SVEX parse failed")
  let lines ← IO.FS.lines reference
  let cold := m.seq.foldl (init := (0, ({} : Std.HashMap String FourVec))) fun (idx, env) (key, _) =>
    let v : Int := if idx % 3 == 0 then 0 else if idx % 3 == 1 then -1 else 123456789
    (idx + 1, env.insert key (FourVec.ofInt v))
  let mut prior := cold.2
  let expectedHeaders := #["STEP 0 0 0", "STEP 1 0 1", "STEP 2 1 1", "STEP 3 1 0",
    "STEP 4 1 0", "STEP 5 1 1", "STEP 6 1 0", "STEP 7 1 1", "STEP 8 0 0",
    "STEP 9 1 1", "ALLX 0 0", "ALLX 0 1"]
  let mut idx := 0
  let mut compared := 0
  let mut steps := 0
  while idx < lines.size do
    let line := lines[idx]!
    unless expectedHeaders[steps]? == some line do
      throw (IO.userError s!"unexpected trace case {line}")
    let (reset, rx, allX) ← match line.splitOn " " with
      | ["STEP", _, rst, rx] => pure (rst == "1", rx == "1", false)
      | ["ALLX", rst, rx] => pure (rst == "1", rx == "1", true)
      | _ => throw (IO.userError s!"bad step header {line}")
    let (pre, low) := halfClockFast m (if allX then {} else prior) false reset rx
    let (post, next) := halfClockFast m low true reset rx
    idx ← checkSection lines (idx + 1) "PRE" m.pre pre
    idx ← checkSection lines idx "POST" m.post post
    idx ← checkSection lines idx "SEQ" m.seq post
    unless allX do prior := next
    compared := compared + m.pre.size + m.post.size + m.seq.size
    steps := steps + 1
    IO.println s!"{line}: {compared} checked"
  unless compared == 113040 && steps == 12 do
    throw (IO.userError s!"unexpected totals {compared} values, {steps} steps")
  IO.println s!"Lean halfClockFast and ACL2 agreed on all {compared} four-state values."
