import shorter.Precision

/-! Emit discounted stock and call quotes in exact integer ticks.
For the initial stock quote, date is zero and strike is blank.
Call dates are numbered from one. Use spread bound e = 3. -/
open Shorter Shorter.Export

def generate (n : Nat) (coarsest : Bool) : IO Unit := do
  let unit := if coarsest then leastUnits n else base n
  let emit := fun z => if coarsest then Shorter.Export.convert n unit z else z
  IO.println "date,asset,strike,bid_ticks,ask_ticks,ticks_per_unit"
  let (b,a) := initial n
  IO.println s!"0,stock,,{emit b},{emit a},{unit}"
  for d in schedule n do
    let t := serial d + 1
    for (k,x,y) in tickbook n d.1 d.2 do
      IO.println s!"{t},call,{k},{emit x},{emit y},{unit}"

def main (args : List String) : IO UInt32 := do
  if let s :: flags := args then
    if flags == [] || flags == ["--coarsest"] then
      if let some n := s.toNat? then
        if n ≥ 2 then
          generate n (!flags.isEmpty)
          return 0
  IO.eprintln "Usage: quotes n [--coarsest]  (integer first-empty round n >= 2)"
  return 2
