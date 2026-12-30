structure Pair (A : Type) (B : Type) : Type where
  first : A
  second : B

inductive Tree : Type
  | leaf : Tree
  | node : List Tree → Tree

inductive Choice : Prop
  | left : Choice
  | right : Choice

theorem pairEta (pair : Pair Nat Bool) : Pair.mk pair.1 pair.2 = pair := rfl

theorem pairMajor (pair : Pair Nat Bool) :
    Pair.rec (motive := fun _ => Bool) (fun _ second => second) pair = pair.second := rfl

theorem conjunctionMajor (both : True ∧ True) :
    And.rec (motive := fun _ => Nat) (fun _ _ => 3) both = 3 := rfl

theorem equalityMajor (left : Nat) (same : left = left) :
    Eq.rec (motive := fun _ _ => Nat) 5 same = 5 := rfl

theorem treeIdentity (tree : Tree) : tree = tree := rfl

theorem choiceProof (choice : Choice) : Choice :=
  Choice.rec (motive := fun _ => Choice) .right .left choice

theorem quotientLift {A : Type} {r : A → A → Prop} (f : A → Nat) (h : ∀ a b, r a b → f a = f b) (a : A) :
    Quot.lift f h (Quot.mk r a) = f a := rfl

theorem quotientSound {A : Type} {r : A → A → Prop} (a b : A) (h : r a b) : Quot.mk r a = Quot.mk r b :=
  Quot.sound h

theorem textBytes : "é😀".toByteArray.size = 6 := rfl

theorem textIdentity : "é😀" = "\u00e9😀" := rfl

inductive ConditionalChoice.{u} : Sort u
  | left : ConditionalChoice
  | right : ConditionalChoice

theorem conditionalRec (choice : ConditionalChoice.{1}) (P : Prop) (left right : P) : P :=
  ConditionalChoice.rec (motive := fun _ => P) left right choice
