import Lanoda.Shell.Semantics
/-! The semantics with a limit for the number of nested steps. The Lean kernel can compute it. Each result is a result of the semantics. -/
namespace Lanoda.Shell

/-- The same as `k v`, but the Lean kernel computes the number `v` first. Without it, the kernel computes a stored number again at each read. -/
def forced {α : Type} (v : Int) (k : Int → α) : α := match v with
  | .ofNat 0 => k (.ofNat 0)
  | .ofNat (n + 1) => k (.ofNat (n + 1))
  | .negSucc 0 => k (.negSucc 0)
  | .negSucc (n + 1) => k (.negSucc (n + 1))

theorem forced_eq {α : Type} {v : Int} {k : Int → α} : forced v k = k v := by unfold forced; split <;> rfl

def forcedAll {α : Type} : List Int → (List Int → α) → α
  | [], k => k []
  | v :: vs, k => forced v fun v => forcedAll vs fun vs => k (v :: vs)

theorem forcedAll_eq {α : Type} : ∀ {vs : List Int} {k : List Int → α}, forcedAll vs k = k vs
  | [], _ => rfl
  | v :: vs, k => by simp only [forcedAll, forced_eq, forcedAll_eq]

/-- The entry for a name, or `d` when the list has no entry. -/
def look {α : Type} : List (String × α) → String → α → α
  | [], _, d => d
  | e :: l, x, d => if x = e.1 then e.2 else look l x d

/-- The list with the new entry `v` for the name `x`. It has at most one entry for each name. -/
def enlist {α : Type} : List (String × α) → String → α → List (String × α)
  | [], x, v => [(x, v)]
  | e :: l, x, v => if x = e.1 then (x, v) :: l else e :: enlist l x v

theorem look_enlist {α : Type} {x y : String} {v d : α} : ∀ {l : List (String × α)}, look (enlist l x v) y d = if y = x then v else look l y d
  | [] => rfl
  | e :: l => by
    unfold enlist
    split
    · rename_i h
      subst h
      simp only [look]
      split <;> rfl
    · rename_i h
      simp only [look, look_enlist (l := l)]
      split
      · rename_i q
        subst q
        rw [if_neg (Ne.symm h)]
      · rfl

/-- The same as `k (enlist l x (h (look l x d)))`, but the Lean kernel computes the whole list first. -/
def amend {α β : Type} : List (String × α) → String → α → (α → α) → (List (String × α) → β) → β
  | [], x, d, h, k => k [(x, h d)]
  | e :: l, x, d, h, k => if x = e.1 then k ((x, h e.2) :: l) else amend l x d h fun l => k (e :: l)

theorem amend_eq {α β : Type} {x : String} {d : α} {h : α → α} : ∀ {l : List (String × α)} {k : List (String × α) → β},
    amend l x d h k = k (enlist l x (h (look l x d)))
  | [], _ => rfl
  | e :: l, k => by
    simp only [amend, enlist, look]
    split
    · rfl
    · exact amend_eq

/-- A state for the computation. It has one entry for each name that changed after the state `base`. -/
structure Fast where
  scalars : List (String × Int)
  arrays : List (String × (Int → Int))
  base : State

def Fast.view (s : Fast) : State := ⟨fun x => look s.scalars x (s.base.scalar x), fun a => look s.arrays a (s.base.array a)⟩
def Fast.setScalar (s : Fast) (x : String) (v : Int) : Fast := { s with scalars := enlist s.scalars x v }
def Fast.setArray (s : Fast) (a : String) (g : Int → Int) : Fast := { s with arrays := enlist s.arrays a g }
def Fast.storeAt (s : Fast) (P : Program) (a : String) (i v : Int) : Option Fast :=
  if 0 ≤ i ∧ i < (P.width a).capacity ∧ (P.width a).low ≤ v ∧ v ≤ (P.width a).high then some (s.setArray a (setAt (s.view.array a) i v)) else none

/-- The same as `k (s.setScalar x v)`. -/
def Fast.scalarThen {α : Type} (s : Fast) (x : String) (v : Int) (k : Fast → α) : α := match s with
  | ⟨a, b, c⟩ => amend a x 0 (fun _ => v) fun a => k ⟨a, b, c⟩

/-- The same as `(s.storeAt P a i v).bind k`. -/
def Fast.storeThen {α : Type} (s : Fast) (P : Program) (a : String) (i v : Int) (k : Fast → Option α) : Option α :=
  if 0 ≤ i ∧ i < (P.width a).capacity ∧ (P.width a).low ≤ v ∧ v ≤ (P.width a).high then match s with
    | ⟨p, b, c⟩ => amend b a (c.array a) (fun g => setAt g i v) fun b => k ⟨p, b, c⟩
  else none

theorem Fast.scalar_then {α : Type} {s : Fast} {x v} {k : Fast → α} : s.scalarThen x v k = k (s.setScalar x v) := amend_eq

theorem Fast.store_then {α : Type} {s : Fast} {P : Program} {a i v} {k : Fast → Option α} : s.storeThen P a i v k = (s.storeAt P a i v).bind k := by
  unfold Fast.storeThen Fast.storeAt
  split
  · exact amend_eq
  · rfl

theorem Fast.view_scalar {s : Fast} {x v} : (s.setScalar x v).view = { s.view with scalar := set s.view.scalar x v } := by
  simp only [Fast.view, Fast.setScalar, State.mk.injEq, and_true]
  funext y
  exact look_enlist

theorem Fast.view_array {s : Fast} {a g} : (s.setArray a g).view = { s.view with array := set s.view.array a g } := by
  simp only [Fast.view, Fast.setArray, State.mk.injEq, true_and]
  funext y
  exact look_enlist

theorem Fast.view_store {s : Fast} {P : Program} {a i v s'} (h : s.storeAt P a i v = some s') : P.storeAt s.view a i v = some s'.view := by
  unfold Fast.storeAt at h
  unfold Program.storeAt
  split at h
  · rename_i c
    cases h
    rw [if_pos c, Fast.view_array]
  · cases h

mutual
def callFast (P : Program) : Nat → Nat → String → List Int → Fast → Option (Int × Fast)
  | 0, _, _, _, _ => none
  | k + 1, n, g, vs, s => match n with
    | 0 => none
    | n + 1 => (P.function g).bind fun q => (enter q.params vs).bind fun f => (execFast P k n q.body f s).bind fun
      | (.ret r, _, s') => some (r, s')
      | (.next, _, s') => some (1, s')
      | _ => none
def testFast (P : Program) : Nat → Nat → Frame → Fast → Test → Option (Bool × Fast)
  | 0, _, _, _, _ => none
  | k + 1, n, f, s, t => match t with
    | .arith a => (eval P f s.view a).bind fun x => some (x != 0, s)
    | .call g as => (evalAll P f s.view as).bind fun vs => forcedAll vs fun vs => (callFast P k n g vs s).bind fun r => some (r.1 == 0, r.2)
    | .not t => (testFast P k n f s t).bind fun r => some (!r.1, r.2)
    | .and a b => (testFast P k n f s a).bind fun r => if r.1 then testFast P k n f r.2 b else some r
    | .or a b => (testFast P k n f s a).bind fun r => if r.1 then some r else testFast P k n f r.2 b
def execFast (P : Program) : Nat → Nat → Stmt → Frame → Fast → Option (Flow × Frame × Fast)
  | 0, _, _, _, _ => none
  | k + 1, n, c, f, s => match c with
    | .skip => some (.next, f, s)
    | .seq a b => (execFast P k n a f s).bind fun
      | (.next, f', s') => execFast P k n b f' s'
      | r => some r
    | .setLoc x e => (eval P f s.view e).bind fun v => forced v fun v => some (.next, set f x v, s)
    | .setGlob x e => (eval P f s.view e).bind fun v => forced v fun v => s.scalarThen x v fun s => some (.next, f, s)
    | .store a i e => (eval P f s.view i).bind fun j => (eval P f s.view e).bind fun v => forced j fun j => forced v fun v => s.storeThen P a j v fun s' => some (.next, f, s')
    | .clear a => some (.next, f, s.setArray a fun _ => 0)
    | .run t => (testFast P k n f s t).bind fun r => some (.next, f, r.2)
    | .ite t a b => (testFast P k n f s t).bind fun r => if r.1 then execFast P k n a f r.2 else execFast P k n b f r.2
    | .loop t body step => match n with
      | 0 => none
      | n + 1 => (testFast P k (n + 1) f s t).bind fun r =>
        if r.1 then (execFast P k (n + 1) body f r.2).bind fun
          | (.brk, f', s') => some (.next, f', s')
          | (.ret v, f', s') => some (.ret v, f', s')
          | (_, f', s') => (execFast P k (n + 1) step f' s').bind fun
            | (.next, f'', s'') => execFast P k n (.loop t body step) f'' s''
            | r => some r
        else some (.next, f, r.2)
    | .brk => some (.brk, f, s)
    | .cont => some (.cont, f, s)
    | .ret n => some (.ret n, f, s)
    | .reject => none
    | .host _ => none
end

theorem fast_within (P : Program) : ∀ k, (∀ {n g vs s a s'}, callFast P k n g vs s = some (a, s') → call P n g vs s.view = some (a, s'.view)) ∧
    (∀ {n f s t a s'}, testFast P k n f s t = some (a, s') → test P n f s.view t = some (a, s'.view)) ∧
    ∀ {n c f s r f' s'}, execFast P k n c f s = some (r, f', s') → exec P n c f s.view = some (r, f', s'.view) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun {n g vs s a s'} h => ?_, fun {n f s t a s'} h => ?_, fun {n c f s r f' s'} h => ?_⟩ <;> cases h
  | succ k ih =>
    obtain ⟨hc, ht, he⟩ := ih
    refine ⟨fun {n g vs s a s'} h => ?_, fun {n f s t a s'} h => ?_, fun {n c f s r f' s'} h => ?_⟩
    · cases n with
      | zero => cases h
      | succ n =>
        simp only [callFast, Option.bind_eq_some_iff] at h
        obtain ⟨q, e1, g', e2, ⟨r, f', s1⟩, e3, h⟩ := h
        simp only [call, e1, e2, he e3, Option.bind_some]
        cases r <;> cases h <;> rfl
    · cases t with
      | arith a =>
        simp only [testFast, Option.bind_eq_some_iff] at h
        obtain ⟨x, e, h⟩ := h
        cases h
        simp [test, e]
      | call g as =>
        simp only [testFast, forcedAll_eq, Option.bind_eq_some_iff] at h
        obtain ⟨vs, e, ⟨r, s1⟩, e1, h⟩ := h
        cases h
        simp [test, e, hc e1]
      | not t =>
        simp only [testFast, Option.bind_eq_some_iff] at h
        obtain ⟨⟨r, s1⟩, e, h⟩ := h
        cases h
        simp [test, ht e]
      | and a b =>
        simp only [testFast, Option.bind_eq_some_iff] at h
        obtain ⟨⟨r, s1⟩, e, h⟩ := h
        simp only [test, ht e, Option.bind_some]
        cases r
        · cases h; rfl
        · exact ht h
      | or a b =>
        simp only [testFast, Option.bind_eq_some_iff] at h
        obtain ⟨⟨r, s1⟩, e, h⟩ := h
        simp only [test, ht e, Option.bind_some]
        cases r
        · exact ht h
        · cases h; rfl
    · cases c with
      | seq a b =>
        simp only [execFast, Option.bind_eq_some_iff] at h
        obtain ⟨⟨r, f1, s1⟩, e, h⟩ := h
        simp only [exec, he e, Option.bind_some]
        cases r <;> first | exact he h | (cases h; rfl)
      | setLoc x e =>
        simp only [execFast, forced_eq, Option.bind_eq_some_iff] at h
        obtain ⟨v, e, h⟩ := h
        cases h
        simp [exec, e]
      | setGlob x e =>
        simp only [execFast, forced_eq, Fast.scalar_then, Option.bind_eq_some_iff] at h
        obtain ⟨v, e, h⟩ := h
        cases h
        simp [exec, e, Fast.view_scalar]
      | store a i e =>
        simp only [execFast, forced_eq, Fast.store_then, Option.bind_eq_some_iff] at h
        obtain ⟨j, e1, v, e2, s1, e3, h⟩ := h
        cases h
        simp [exec, e1, e2, Fast.view_store e3]
      | clear a =>
        cases h
        simp [exec, Fast.view_array]
      | run t =>
        simp only [execFast, Option.bind_eq_some_iff] at h
        obtain ⟨⟨r, s1⟩, e, h⟩ := h
        cases h
        simp [exec, ht e]
      | ite t a b =>
        simp only [execFast, Option.bind_eq_some_iff] at h
        obtain ⟨⟨r, s1⟩, e, h⟩ := h
        simp only [exec, ht e, Option.bind_some]
        cases r <;> exact he h
      | loop t body step =>
        cases n with
        | zero => cases h
        | succ n =>
          simp only [execFast, Option.bind_eq_some_iff] at h
          obtain ⟨⟨r, s1⟩, e, h⟩ := h
          simp only [exec, ht e, Option.bind_some]
          cases r
          · cases h; rfl
          · simp only [ite_true, Option.bind_eq_some_iff] at h ⊢
            obtain ⟨⟨r, f1, s2⟩, e1, h⟩ := h
            refine ⟨_, he e1, ?_⟩
            cases r <;> first
              | (cases h; rfl)
              | (simp only [Option.bind_eq_some_iff] at h ⊢
                 obtain ⟨⟨r, f2, s3⟩, e2, h⟩ := h
                 refine ⟨_, he e2, ?_⟩
                 cases r <;> first | exact he h | (cases h; rfl))
      | _ => cases h <;> simp only [exec]

/-- The computation from the state `s`. -/
def callBy (P : Program) (k n : Nat) (g : String) (vs : List Int) (s : State) : Option (Int × State) :=
  (callFast P k n g vs ⟨[], [], s⟩).map fun r => (r.1, r.2.view)

/-- A computed result is a result of the semantics. -/
theorem call_of {P : Program} {k n g vs s r} (h : callBy P k n g vs s = some r) : call P n g vs s = some r := by
  simp only [callBy, Option.map_eq_some_iff] at h
  obtain ⟨⟨a, s'⟩, e, rfl⟩ := h
  exact (fast_within P k).1 e
end Lanoda.Shell
