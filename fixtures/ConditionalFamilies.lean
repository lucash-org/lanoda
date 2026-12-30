import Lean

open Lean in
run_meta addDecl (.inductDecl [`u] 0 [{
  name := `ConditionalChoice
  type := .sort (.param `u)
  ctors := [
    { name := `ConditionalChoice.left, type := .const `ConditionalChoice [.param `u] },
    { name := `ConditionalChoice.right, type := .const `ConditionalChoice [.param `u] }]
}] false)

theorem conditionalRec (choice : ConditionalChoice.{1}) (P : Prop) (left right : P) : P :=
  ConditionalChoice.rec (motive := fun _ => P) left right choice
