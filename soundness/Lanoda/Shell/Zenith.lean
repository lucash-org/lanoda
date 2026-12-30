import Lanoda.Shell.Start
import Lanoda.Shell.Dawn
/-! A file with three declarations. The first one is a family `B` (the constant 5) of the type `Prop → Prop`. Its argument is a parameter, and it has the
constructors 6 of the type `∀ a, a → B a` and 7 of the type `∀ a, B a → B a`, and the recursor 8. The second one is the definition 9 of the type `Prop` with
the value `∀ a, a → a`. The third one is a proposition `T` (the constant 10) with the constructors 11 of the type `B 9 → T` and 12 of the type `T → T`, and with
the recursor 13. Thus a group comes after an earlier family with a parameter, and it uses this family. The kernel accepts the file, and all conditions of
`script_sound` about the state are true. The table `permanentTable` has the places that the hash function of the kernel gives. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full

/-- The value of a table with few entries. The other entries are 0. -/
def lookIn : List (Int × Int) → Int → Int
  | [], _ => 0
  | e :: l, i => if i = e.1 then e.2 else lookIn l i

/-- The entries of the state `zenith`. -/
def zenithTable : String → List (Int × Int)
  | "permanentTable" => [(34951131, 1), (217343165, 2), (250847199, 3), (172134922, 4), (169599350, 5), (123491348, 6), (215437063, 7), (71117057, 8), (217520572, 9), (94231160, 10), (9453410, 11), (91938984, 12), (107369015, 13), (37292102, 14), (251113422, 15), (25315432, 16), (255533151, 17), (117790118, 18), (100819841, 19), (34837777, 20), (69803879, 21), (248780752, 22), (257319437, 23), (245547092, 24), (66614294, 25), (206686806, 26), (189434985, 27), (166639107, 28), (214919080, 29), (75423911, 30), (267734672, 31), (233582841, 32), (97788893, 33), (42522177, 34), (71875061, 35), (262246924, 36), (195273078, 37), (150120411, 38), (100028188, 39), (207467746, 40), (3143403, 41), (170088402, 42), (98915699, 43), (173643778, 44), (184133924, 45), (141908041, 46), (216131919, 47), (107978194, 48), (120988937, 49), (211315549, 50), (99943683, 51), (102943233, 52), (44630734, 53), (207148249, 54), (148138709, 55), (89389912, 56), (223325889, 57), (184013486, 58), (29770439, 59), (157898860, 60), (231178766, 61), (165086429, 62), (181880386, 63), (77299151, 64), (90201168, 65), (54943829, 66), (63684337, 67), (98411687, 68), (223862070, 69), (174024760, 70), (124872553, 71), (45137613, 72), (141792780, 73), (188964148, 74), (126294474, 75), (108548159, 76), (255699379, 77), (184919374, 78), (30879484, 79), (215900610, 80), (125681552, 81), (227509045, 82), (222919371, 83), (139102258, 84), (146248637, 85), (154578512, 86), (127092305, 87), (67293100, 88)]
  | "nodeTag" => [(1, 2), (2, 3), (3, 6), (4, 1), (5, 1), (6, 4), (7, 6), (8, 6), (9, 4), (10, 6), (11, 6), (12, 6), (13, 3), (14, 1), (15, 4), (16, 4), (17, 4), (18, 6), (19, 4), (20, 4), (21, 1), (22, 3), (23, 1), (24, 4), (25, 4), (26, 4), (27, 6), (28, 6), (29, 4), (30, 4), (31, 6), (32, 6), (33, 6), (34, 6), (35, 6), (36, 5), (37, 5), (38, 5), (39, 5), (40, 5), (41, 3), (42, 4), (43, 4), (44, 4), (45, 4), (46, 4), (47, 4), (48, 4), (49, 5), (50, 5), (51, 5), (52, 5), (53, 5), (54, 6), (55, 6), (56, 3), (57, 4), (58, 3), (59, 6), (60, 6), (61, 6), (62, 3), (63, 4), (64, 4), (65, 6), (66, 3), (67, 4), (68, 4), (69, 6), (70, 6), (71, 6), (72, 6), (73, 6), (74, 6), (75, 5), (76, 5), (77, 5), (78, 5), (79, 3), (80, 4), (81, 4), (82, 4), (83, 4), (84, 4), (85, 5), (86, 5), (87, 5), (88, 5)]
  | "nodeLeft" => [(1, 1), (2, 5), (3, 1), (5, 1), (6, 2), (7, 4), (8, 1), (9, 2), (10, 9), (11, 1), (12, 9), (13, 6), (14, 2), (15, 13), (16, 15), (17, 5), (18, 5), (19, 2), (20, 14), (21, 3), (22, 7), (23, 4), (24, 22), (25, 24), (26, 21), (27, 20), (28, 19), (29, 2), (30, 21), (31, 29), (32, 28), (33, 18), (34, 12), (35, 1), (36, 21), (37, 28), (38, 18), (39, 12), (40, 1), (41, 8), (42, 41), (43, 42), (44, 43), (45, 44), (46, 45), (47, 5), (48, 47), (49, 29), (50, 28), (51, 18), (52, 12), (53, 1), (54, 4), (55, 1), (56, 9), (57, 2), (58, 10), (59, 57), (60, 58), (61, 58), (62, 11), (63, 62), (64, 5), (65, 57), (66, 12), (67, 66), (68, 21), (69, 20), (70, 58), (71, 58), (72, 70), (73, 65), (74, 61), (75, 57), (76, 70), (77, 65), (78, 61), (79, 13), (80, 79), (81, 80), (82, 81), (83, 82), (84, 47), (85, 58), (86, 70), (87, 65), (88, 61)]
  | "nodeRight" => [(3, 1), (6, 5), (7, 6), (8, 7), (9, 4), (10, 6), (11, 10), (12, 1), (15, 14), (16, 4), (17, 16), (18, 17), (19, 14), (20, 4), (24, 23), (25, 5), (26, 25), (27, 26), (28, 27), (29, 21), (30, 4), (31, 30), (32, 31), (33, 32), (34, 33), (35, 34), (36, 20), (37, 36), (38, 37), (39, 38), (40, 39), (42, 23), (43, 21), (44, 14), (45, 5), (46, 4), (47, 4), (48, 46), (49, 48), (50, 49), (51, 50), (52, 51), (53, 52), (54, 5), (55, 54), (57, 56), (59, 58), (60, 58), (61, 1), (63, 4), (64, 63), (65, 64), (67, 5), (68, 67), (69, 68), (70, 69), (71, 30), (72, 71), (73, 72), (74, 73), (75, 20), (76, 75), (77, 76), (78, 77), (80, 21), (81, 14), (82, 5), (83, 4), (84, 83), (85, 84), (86, 85), (87, 86), (88, 87)]
  | "nodeBound" => [(4, 1), (5, 2), (6, 2), (7, 1), (9, 1), (10, 1), (12, 1), (14, 3), (15, 3), (16, 3), (17, 3), (18, 2), (19, 3), (20, 3), (21, 4), (23, 5), (24, 5), (25, 5), (26, 5), (27, 4), (28, 3), (29, 4), (30, 4), (31, 4), (32, 3), (33, 2), (34, 1), (36, 4), (37, 3), (38, 2), (39, 1), (42, 5), (43, 5), (44, 5), (45, 5), (46, 5), (47, 2), (48, 5), (49, 4), (50, 3), (51, 2), (52, 1), (54, 1), (63, 1), (64, 2), (65, 1), (67, 2), (68, 4), (69, 3), (70, 2), (71, 3), (72, 2), (73, 1), (75, 2), (76, 2), (77, 1), (80, 4), (81, 4), (82, 4), (83, 4), (84, 4), (85, 3), (86, 2), (87, 1)]
  | "levelTag" => [(1, 1), (2, 2)]
  | "levelLeft" => [(2, 1)]
  | "declName" => [(1, 5), (2, 9), (3, 10)]
  | "declarationKind" => [(1, 6), (2, 2), (3, 6)]
  | "declarationTypes" => [(1, 1), (3, 1)]
  | "declarationStart" => [(3, 4)]
  | "declarationRecursors" => [(1, 1), (3, 1)]
  | "declarationConstructors" => [(1, 2), (3, 2)]
  | "constructorList" => [(0, 5), (1, 8), (2, 6), (3, 7), (4, 10), (5, 13), (6, 11), (7, 12)]
  | "constantKind" => [(5, 6), (6, 7), (7, 7), (8, 8), (9, 2), (10, 6), (11, 7), (12, 7), (13, 8)]
  | "constantType" => [(5, 3), (6, 8), (7, 11), (8, 35), (9, 1), (10, 1), (11, 59), (12, 60), (13, 74)]
  | "constantValue" => [(9, 55)]
  | "constantJob" => [(5, 1), (6, 1), (7, 1), (8, 1), (9, 2), (10, 3), (11, 3), (12, 3), (13, 3)]
  | "constantStage" => [(5, 1), (6, 2), (7, 2), (8, 3), (9, 1), (10, 1), (11, 2), (12, 2), (13, 3)]
  | "inductiveConstructorCount" => [(5, 2), (10, 2)]
  | "inductiveConstructorStart" => [(5, 2), (10, 6)]
  | "inductiveParameters" => [(5, 1)]
  | "inductiveRecursive" => [(5, 1), (10, 1)]
  | "constructorInductive" => [(6, 5), (7, 5), (11, 10), (12, 10)]
  | "constructorIndex" => [(7, 1), (12, 1)]
  | "constructorParameters" => [(6, 1), (7, 1)]
  | "constructorFields" => [(6, 1), (7, 1), (11, 1), (12, 1)]
  | "recursorParameters" => [(8, 1)]
  | "recursorMotives" => [(8, 1), (13, 1)]
  | "recursorMinors" => [(8, 2), (13, 2)]
  | "recursorRuleCount" => [(8, 2), (13, 2)]
  | "recursorRuleStart" => [(8, 1), (13, 3)]
  | "ruleConstructor" => [(1, 6), (2, 7), (3, 11), (4, 12)]
  | "ruleFields" => [(1, 1), (2, 1), (3, 1), (4, 1)]
  | "ruleValue" => [(1, 40), (2, 53), (3, 78), (4, 88)]
  | "nameParent" => [(8, 5), (13, 10)]
  | "nameText" => [(8, 1), (13, 1)]
  | "textLength" => [(1, 3)]
  | "textBytes" => [(0, 114), (1, 101), (2, 99)]
  | _ => []

/-- The numbers of the state `zenith`. -/
def zenithCount : String → Int
  | "levelCount" => 3
  | "nodeCount" => 89
  | "temporaryBase" => 89
  | "pairCount" => 1
  | "naturalCount" => 1
  | "pairBase" => 1
  | "naturalBase" => 1
  | "propositionSort" => 1
  | "currentDeclaration" => 1
  | "oneLevel" => 2
  | "fuelLimit" => 1000
  | _ => 0

/-- The state before the first declaration. -/
def zenith : State := ⟨zenithCount, fun a => lookIn (zenithTable a)⟩

theorem lookIn_key : ∀ {l : List (Int × Int)} {i}, lookIn l i ≠ 0 → i ∈ l.map Prod.fst
  | [], _, h => absurd rfl h
  | e :: l, i, h => by
    unfold lookIn at h
    split at h
    · rename_i q; exact q ▸ List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookIn_key h)

/-- A property of the entries of a table and of 0 is a property of each value of the table. -/
theorem lookIn_all {l : List (Int × Int)} {C : Int → Prop} (z : C 0) (h : ∀ e ∈ l, C e.2) (i : Int) : C (lookIn l i) := by
  induction l with
  | nil => exact z
  | cons e l ih =>
    unfold lookIn
    split
    · exact h e (List.mem_cons_self ..)
    · exact ih fun x m => h x (List.mem_cons_of_mem _ m)

theorem zenith_key {a : String} {i : Int} (h : zenith.array a i ≠ 0) : i ∈ (zenithTable a).map Prod.fst := lookIn_key h
theorem zenith_empty {a : String} (h : zenithTable a = []) (i : Int) : zenith.array a i = 0 := by
  show lookIn (zenithTable a) i = 0
  rw [h]; rfl

theorem zenith_level1 : Den zenith 1 .zero := .zero (by decide)
theorem zenith_level2 : Den zenith 2 (.succ .zero) := .succ (by decide) zenith_level1
theorem zenith_1 : Holds zenith 1 (.sort .zero) := .sort ⟨by decide, by decide⟩ (by decide +kernel) zenith_level1
theorem zenith_2 : Holds zenith 2 (.const 5 []) := .const ⟨by decide, by decide⟩ (by decide +kernel) (by decide) .nil
theorem zenith_3 : Holds zenith 3 (.pi (.sort .zero) (.sort .zero)) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_1 zenith_1
theorem zenith_4 : Holds zenith 4 (.var 0) := .var ⟨by decide, by decide⟩ (by decide +kernel) (by decide)
theorem zenith_5 : Holds zenith 5 (.var 1) := .var ⟨by decide, by decide⟩ (by decide +kernel) (by decide)
theorem zenith_6 : Holds zenith 6 (.app (.const 5 []) (.var 1)) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_2 zenith_5
theorem zenith_7 : Holds zenith 7 (.pi (.var 0) (.app (.const 5 []) (.var 1))) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_4 zenith_6
theorem zenith_8 : Holds zenith 8 (.pi (.sort .zero) (.pi (.var 0) (.app (.const 5 []) (.var 1)))) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_1 zenith_7
theorem zenith_9 : Holds zenith 9 (.app (.const 5 []) (.var 0)) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_2 zenith_4
theorem zenith_10 : Holds zenith 10 (.pi (.app (.const 5 []) (.var 0)) (.app (.const 5 []) (.var 1))) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_9 zenith_6
theorem zenith_11 : Holds zenith 11 (.pi (.sort .zero) (.pi (.app (.const 5 []) (.var 0)) (.app (.const 5 []) (.var 1)))) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_1 zenith_10
theorem zenith_12 : Holds zenith 12 (.pi (.app (.const 5 []) (.var 0)) (.sort .zero)) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_9 zenith_1
theorem zenith_13 : Holds zenith 13 (.const 6 []) := .const ⟨by decide, by decide⟩ (by decide +kernel) (by decide) .nil
theorem zenith_14 : Holds zenith 14 (.var 2) := .var ⟨by decide, by decide⟩ (by decide +kernel) (by decide)
theorem zenith_15 : Holds zenith 15 (.app (.const 6 []) (.var 2)) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_13 zenith_14
theorem zenith_16 : Holds zenith 16 (.app (.app (.const 6 []) (.var 2)) (.var 0)) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_15 zenith_4
theorem zenith_17 : Holds zenith 17 (.app (.var 1) (.app (.app (.const 6 []) (.var 2)) (.var 0))) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_5 zenith_16
theorem zenith_18 : Holds zenith 18 (.pi (.var 1) (.app (.var 1) (.app (.app (.const 6 []) (.var 2)) (.var 0)))) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_5 zenith_17
theorem zenith_19 : Holds zenith 19 (.app (.const 5 []) (.var 2)) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_2 zenith_14
theorem zenith_20 : Holds zenith 20 (.app (.var 2) (.var 0)) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_14 zenith_4
theorem zenith_21 : Holds zenith 21 (.var 3) := .var ⟨by decide, by decide⟩ (by decide +kernel) (by decide)
theorem zenith_22 : Holds zenith 22 (.const 7 []) := .const ⟨by decide, by decide⟩ (by decide +kernel) (by decide) .nil
theorem zenith_23 : Holds zenith 23 (.var 4) := .var ⟨by decide, by decide⟩ (by decide +kernel) (by decide)
theorem zenith_24 : Holds zenith 24 (.app (.const 7 []) (.var 4)) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_22 zenith_23
theorem zenith_25 : Holds zenith 25 (.app (.app (.const 7 []) (.var 4)) (.var 1)) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_24 zenith_5
theorem zenith_26 : Holds zenith 26 (.app (.var 3) (.app (.app (.const 7 []) (.var 4)) (.var 1))) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_21 zenith_25
theorem zenith_27 : Holds zenith 27 (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.app (.const 7 []) (.var 4)) (.var 1)))) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_20 zenith_26
theorem zenith_28 : Holds zenith 28 (.pi (.app (.const 5 []) (.var 2)) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.app (.const 7 []) (.var 4)) (.var 1))))) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_19 zenith_27
theorem zenith_29 : Holds zenith 29 (.app (.const 5 []) (.var 3)) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_2 zenith_21
theorem zenith_30 : Holds zenith 30 (.app (.var 3) (.var 0)) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_21 zenith_4
theorem zenith_31 : Holds zenith 31 (.pi (.app (.const 5 []) (.var 3)) (.app (.var 3) (.var 0))) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_29 zenith_30
theorem zenith_32 : Holds zenith 32 (.pi (.pi (.app (.const 5 []) (.var 2)) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.app (.const 7 []) (.var 4)) (.var 1))))) (.pi (.app (.const 5 []) (.var 3)) (.app (.var 3) (.var 0)))) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_28 zenith_31
theorem zenith_33 : Holds zenith 33 (.pi (.pi (.var 1) (.app (.var 1) (.app (.app (.const 6 []) (.var 2)) (.var 0)))) (.pi (.pi (.app (.const 5 []) (.var 2)) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.app (.const 7 []) (.var 4)) (.var 1))))) (.pi (.app (.const 5 []) (.var 3)) (.app (.var 3) (.var 0))))) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_18 zenith_32
theorem zenith_34 : Holds zenith 34 (.pi (.pi (.app (.const 5 []) (.var 0)) (.sort .zero)) (.pi (.pi (.var 1) (.app (.var 1) (.app (.app (.const 6 []) (.var 2)) (.var 0)))) (.pi (.pi (.app (.const 5 []) (.var 2)) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.app (.const 7 []) (.var 4)) (.var 1))))) (.pi (.app (.const 5 []) (.var 3)) (.app (.var 3) (.var 0)))))) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_12 zenith_33
theorem zenith_35 : Holds zenith 35 (.pi (.sort .zero) (.pi (.pi (.app (.const 5 []) (.var 0)) (.sort .zero)) (.pi (.pi (.var 1) (.app (.var 1) (.app (.app (.const 6 []) (.var 2)) (.var 0)))) (.pi (.pi (.app (.const 5 []) (.var 2)) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.app (.const 7 []) (.var 4)) (.var 1))))) (.pi (.app (.const 5 []) (.var 3)) (.app (.var 3) (.var 0))))))) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_1 zenith_34
theorem zenith_36 : Holds zenith 36 (.lam (.var 3) (.app (.var 2) (.var 0))) := .lam ⟨by decide, by decide⟩ (by decide +kernel) zenith_21 zenith_20
theorem zenith_37 : Holds zenith 37 (.lam (.pi (.app (.const 5 []) (.var 2)) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.app (.const 7 []) (.var 4)) (.var 1))))) (.lam (.var 3) (.app (.var 2) (.var 0)))) := .lam ⟨by decide, by decide⟩ (by decide +kernel) zenith_28 zenith_36
theorem zenith_38 : Holds zenith 38 (.lam (.pi (.var 1) (.app (.var 1) (.app (.app (.const 6 []) (.var 2)) (.var 0)))) (.lam (.pi (.app (.const 5 []) (.var 2)) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.app (.const 7 []) (.var 4)) (.var 1))))) (.lam (.var 3) (.app (.var 2) (.var 0))))) := .lam ⟨by decide, by decide⟩ (by decide +kernel) zenith_18 zenith_37
theorem zenith_39 : Holds zenith 39 (.lam (.pi (.app (.const 5 []) (.var 0)) (.sort .zero)) (.lam (.pi (.var 1) (.app (.var 1) (.app (.app (.const 6 []) (.var 2)) (.var 0)))) (.lam (.pi (.app (.const 5 []) (.var 2)) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.app (.const 7 []) (.var 4)) (.var 1))))) (.lam (.var 3) (.app (.var 2) (.var 0)))))) := .lam ⟨by decide, by decide⟩ (by decide +kernel) zenith_12 zenith_38
theorem zenith_40 : Holds zenith 40 (.lam (.sort .zero) (.lam (.pi (.app (.const 5 []) (.var 0)) (.sort .zero)) (.lam (.pi (.var 1) (.app (.var 1) (.app (.app (.const 6 []) (.var 2)) (.var 0)))) (.lam (.pi (.app (.const 5 []) (.var 2)) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.app (.const 7 []) (.var 4)) (.var 1))))) (.lam (.var 3) (.app (.var 2) (.var 0))))))) := .lam ⟨by decide, by decide⟩ (by decide +kernel) zenith_1 zenith_39
theorem zenith_41 : Holds zenith 41 (.const 8 []) := .const ⟨by decide, by decide⟩ (by decide +kernel) (by decide) .nil
theorem zenith_42 : Holds zenith 42 (.app (.const 8 []) (.var 4)) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_41 zenith_23
theorem zenith_43 : Holds zenith 43 (.app (.app (.const 8 []) (.var 4)) (.var 3)) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_42 zenith_21
theorem zenith_44 : Holds zenith 44 (.app (.app (.app (.const 8 []) (.var 4)) (.var 3)) (.var 2)) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_43 zenith_14
theorem zenith_45 : Holds zenith 45 (.app (.app (.app (.app (.const 8 []) (.var 4)) (.var 3)) (.var 2)) (.var 1)) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_44 zenith_5
theorem zenith_46 : Holds zenith 46 (.app (.app (.app (.app (.app (.const 8 []) (.var 4)) (.var 3)) (.var 2)) (.var 1)) (.var 0)) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_45 zenith_4
theorem zenith_47 : Holds zenith 47 (.app (.var 1) (.var 0)) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_5 zenith_4
theorem zenith_48 : Holds zenith 48 (.app (.app (.var 1) (.var 0)) (.app (.app (.app (.app (.app (.const 8 []) (.var 4)) (.var 3)) (.var 2)) (.var 1)) (.var 0))) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_47 zenith_46
theorem zenith_49 : Holds zenith 49 (.lam (.app (.const 5 []) (.var 3)) (.app (.app (.var 1) (.var 0)) (.app (.app (.app (.app (.app (.const 8 []) (.var 4)) (.var 3)) (.var 2)) (.var 1)) (.var 0)))) := .lam ⟨by decide, by decide⟩ (by decide +kernel) zenith_29 zenith_48
theorem zenith_50 : Holds zenith 50 (.lam (.pi (.app (.const 5 []) (.var 2)) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.app (.const 7 []) (.var 4)) (.var 1))))) (.lam (.app (.const 5 []) (.var 3)) (.app (.app (.var 1) (.var 0)) (.app (.app (.app (.app (.app (.const 8 []) (.var 4)) (.var 3)) (.var 2)) (.var 1)) (.var 0))))) := .lam ⟨by decide, by decide⟩ (by decide +kernel) zenith_28 zenith_49
theorem zenith_51 : Holds zenith 51 (.lam (.pi (.var 1) (.app (.var 1) (.app (.app (.const 6 []) (.var 2)) (.var 0)))) (.lam (.pi (.app (.const 5 []) (.var 2)) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.app (.const 7 []) (.var 4)) (.var 1))))) (.lam (.app (.const 5 []) (.var 3)) (.app (.app (.var 1) (.var 0)) (.app (.app (.app (.app (.app (.const 8 []) (.var 4)) (.var 3)) (.var 2)) (.var 1)) (.var 0)))))) := .lam ⟨by decide, by decide⟩ (by decide +kernel) zenith_18 zenith_50
theorem zenith_52 : Holds zenith 52 (.lam (.pi (.app (.const 5 []) (.var 0)) (.sort .zero)) (.lam (.pi (.var 1) (.app (.var 1) (.app (.app (.const 6 []) (.var 2)) (.var 0)))) (.lam (.pi (.app (.const 5 []) (.var 2)) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.app (.const 7 []) (.var 4)) (.var 1))))) (.lam (.app (.const 5 []) (.var 3)) (.app (.app (.var 1) (.var 0)) (.app (.app (.app (.app (.app (.const 8 []) (.var 4)) (.var 3)) (.var 2)) (.var 1)) (.var 0))))))) := .lam ⟨by decide, by decide⟩ (by decide +kernel) zenith_12 zenith_51
theorem zenith_53 : Holds zenith 53 (.lam (.sort .zero) (.lam (.pi (.app (.const 5 []) (.var 0)) (.sort .zero)) (.lam (.pi (.var 1) (.app (.var 1) (.app (.app (.const 6 []) (.var 2)) (.var 0)))) (.lam (.pi (.app (.const 5 []) (.var 2)) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.app (.const 7 []) (.var 4)) (.var 1))))) (.lam (.app (.const 5 []) (.var 3)) (.app (.app (.var 1) (.var 0)) (.app (.app (.app (.app (.app (.const 8 []) (.var 4)) (.var 3)) (.var 2)) (.var 1)) (.var 0)))))))) := .lam ⟨by decide, by decide⟩ (by decide +kernel) zenith_1 zenith_52
theorem zenith_54 : Holds zenith 54 (.pi (.var 0) (.var 1)) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_4 zenith_5
theorem zenith_55 : Holds zenith 55 (.pi (.sort .zero) (.pi (.var 0) (.var 1))) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_1 zenith_54
theorem zenith_56 : Holds zenith 56 (.const 9 []) := .const ⟨by decide, by decide⟩ (by decide +kernel) (by decide) .nil
theorem zenith_57 : Holds zenith 57 (.app (.const 5 []) (.const 9 [])) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_2 zenith_56
theorem zenith_58 : Holds zenith 58 (.const 10 []) := .const ⟨by decide, by decide⟩ (by decide +kernel) (by decide) .nil
theorem zenith_59 : Holds zenith 59 (.pi (.app (.const 5 []) (.const 9 [])) (.const 10 [])) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_57 zenith_58
theorem zenith_60 : Holds zenith 60 (.pi (.const 10 []) (.const 10 [])) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_58 zenith_58
theorem zenith_61 : Holds zenith 61 (.pi (.const 10 []) (.sort .zero)) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_58 zenith_1
theorem zenith_62 : Holds zenith 62 (.const 11 []) := .const ⟨by decide, by decide⟩ (by decide +kernel) (by decide) .nil
theorem zenith_63 : Holds zenith 63 (.app (.const 11 []) (.var 0)) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_62 zenith_4
theorem zenith_64 : Holds zenith 64 (.app (.var 1) (.app (.const 11 []) (.var 0))) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_5 zenith_63
theorem zenith_65 : Holds zenith 65 (.pi (.app (.const 5 []) (.const 9 [])) (.app (.var 1) (.app (.const 11 []) (.var 0)))) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_57 zenith_64
theorem zenith_66 : Holds zenith 66 (.const 12 []) := .const ⟨by decide, by decide⟩ (by decide +kernel) (by decide) .nil
theorem zenith_67 : Holds zenith 67 (.app (.const 12 []) (.var 1)) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_66 zenith_5
theorem zenith_68 : Holds zenith 68 (.app (.var 3) (.app (.const 12 []) (.var 1))) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_21 zenith_67
theorem zenith_69 : Holds zenith 69 (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.const 12 []) (.var 1)))) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_20 zenith_68
theorem zenith_70 : Holds zenith 70 (.pi (.const 10 []) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.const 12 []) (.var 1))))) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_58 zenith_69
theorem zenith_71 : Holds zenith 71 (.pi (.const 10 []) (.app (.var 3) (.var 0))) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_58 zenith_30
theorem zenith_72 : Holds zenith 72 (.pi (.pi (.const 10 []) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.const 12 []) (.var 1))))) (.pi (.const 10 []) (.app (.var 3) (.var 0)))) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_70 zenith_71
theorem zenith_73 : Holds zenith 73 (.pi (.pi (.app (.const 5 []) (.const 9 [])) (.app (.var 1) (.app (.const 11 []) (.var 0)))) (.pi (.pi (.const 10 []) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.const 12 []) (.var 1))))) (.pi (.const 10 []) (.app (.var 3) (.var 0))))) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_65 zenith_72
theorem zenith_74 : Holds zenith 74 (.pi (.pi (.const 10 []) (.sort .zero)) (.pi (.pi (.app (.const 5 []) (.const 9 [])) (.app (.var 1) (.app (.const 11 []) (.var 0)))) (.pi (.pi (.const 10 []) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.const 12 []) (.var 1))))) (.pi (.const 10 []) (.app (.var 3) (.var 0)))))) := .pi ⟨by decide, by decide⟩ (by decide +kernel) zenith_61 zenith_73
theorem zenith_75 : Holds zenith 75 (.lam (.app (.const 5 []) (.const 9 [])) (.app (.var 2) (.var 0))) := .lam ⟨by decide, by decide⟩ (by decide +kernel) zenith_57 zenith_20
theorem zenith_76 : Holds zenith 76 (.lam (.pi (.const 10 []) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.const 12 []) (.var 1))))) (.lam (.app (.const 5 []) (.const 9 [])) (.app (.var 2) (.var 0)))) := .lam ⟨by decide, by decide⟩ (by decide +kernel) zenith_70 zenith_75
theorem zenith_77 : Holds zenith 77 (.lam (.pi (.app (.const 5 []) (.const 9 [])) (.app (.var 1) (.app (.const 11 []) (.var 0)))) (.lam (.pi (.const 10 []) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.const 12 []) (.var 1))))) (.lam (.app (.const 5 []) (.const 9 [])) (.app (.var 2) (.var 0))))) := .lam ⟨by decide, by decide⟩ (by decide +kernel) zenith_65 zenith_76
theorem zenith_78 : Holds zenith 78 (.lam (.pi (.const 10 []) (.sort .zero)) (.lam (.pi (.app (.const 5 []) (.const 9 [])) (.app (.var 1) (.app (.const 11 []) (.var 0)))) (.lam (.pi (.const 10 []) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.const 12 []) (.var 1))))) (.lam (.app (.const 5 []) (.const 9 [])) (.app (.var 2) (.var 0)))))) := .lam ⟨by decide, by decide⟩ (by decide +kernel) zenith_61 zenith_77
theorem zenith_79 : Holds zenith 79 (.const 13 []) := .const ⟨by decide, by decide⟩ (by decide +kernel) (by decide) .nil
theorem zenith_80 : Holds zenith 80 (.app (.const 13 []) (.var 3)) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_79 zenith_21
theorem zenith_81 : Holds zenith 81 (.app (.app (.const 13 []) (.var 3)) (.var 2)) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_80 zenith_14
theorem zenith_82 : Holds zenith 82 (.app (.app (.app (.const 13 []) (.var 3)) (.var 2)) (.var 1)) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_81 zenith_5
theorem zenith_83 : Holds zenith 83 (.app (.app (.app (.app (.const 13 []) (.var 3)) (.var 2)) (.var 1)) (.var 0)) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_82 zenith_4
theorem zenith_84 : Holds zenith 84 (.app (.app (.var 1) (.var 0)) (.app (.app (.app (.app (.const 13 []) (.var 3)) (.var 2)) (.var 1)) (.var 0))) := .app ⟨by decide, by decide⟩ (by decide +kernel) zenith_47 zenith_83
theorem zenith_85 : Holds zenith 85 (.lam (.const 10 []) (.app (.app (.var 1) (.var 0)) (.app (.app (.app (.app (.const 13 []) (.var 3)) (.var 2)) (.var 1)) (.var 0)))) := .lam ⟨by decide, by decide⟩ (by decide +kernel) zenith_58 zenith_84
theorem zenith_86 : Holds zenith 86 (.lam (.pi (.const 10 []) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.const 12 []) (.var 1))))) (.lam (.const 10 []) (.app (.app (.var 1) (.var 0)) (.app (.app (.app (.app (.const 13 []) (.var 3)) (.var 2)) (.var 1)) (.var 0))))) := .lam ⟨by decide, by decide⟩ (by decide +kernel) zenith_70 zenith_85
theorem zenith_87 : Holds zenith 87 (.lam (.pi (.app (.const 5 []) (.const 9 [])) (.app (.var 1) (.app (.const 11 []) (.var 0)))) (.lam (.pi (.const 10 []) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.const 12 []) (.var 1))))) (.lam (.const 10 []) (.app (.app (.var 1) (.var 0)) (.app (.app (.app (.app (.const 13 []) (.var 3)) (.var 2)) (.var 1)) (.var 0)))))) := .lam ⟨by decide, by decide⟩ (by decide +kernel) zenith_65 zenith_86
theorem zenith_88 : Holds zenith 88 (.lam (.pi (.const 10 []) (.sort .zero)) (.lam (.pi (.app (.const 5 []) (.const 9 [])) (.app (.var 1) (.app (.const 11 []) (.var 0)))) (.lam (.pi (.const 10 []) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.const 12 []) (.var 1))))) (.lam (.const 10 []) (.app (.app (.var 1) (.var 0)) (.app (.app (.app (.app (.const 13 []) (.var 3)) (.var 2)) (.var 1)) (.var 0))))))) := .lam ⟨by decide, by decide⟩ (by decide +kernel) zenith_61 zenith_87

theorem zenith_facts : ∀ n : Nat, 1 ≤ n → n < 89 → ∃ m, Holds zenith n m ∧ Facts zenith n m
  | 0, h, _ => absurd h (by decide)
  | 1, _, _ => ⟨_, zenith_1, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 2, _, _ => ⟨_, zenith_2, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 3, _, _ => ⟨_, zenith_3, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 4, _, _ => ⟨_, zenith_4, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 5, _, _ => ⟨_, zenith_5, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 6, _, _ => ⟨_, zenith_6, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 7, _, _ => ⟨_, zenith_7, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 8, _, _ => ⟨_, zenith_8, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 9, _, _ => ⟨_, zenith_9, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 10, _, _ => ⟨_, zenith_10, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 11, _, _ => ⟨_, zenith_11, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 12, _, _ => ⟨_, zenith_12, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 13, _, _ => ⟨_, zenith_13, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 14, _, _ => ⟨_, zenith_14, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 15, _, _ => ⟨_, zenith_15, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 16, _, _ => ⟨_, zenith_16, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 17, _, _ => ⟨_, zenith_17, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 18, _, _ => ⟨_, zenith_18, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 19, _, _ => ⟨_, zenith_19, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 20, _, _ => ⟨_, zenith_20, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 21, _, _ => ⟨_, zenith_21, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 22, _, _ => ⟨_, zenith_22, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 23, _, _ => ⟨_, zenith_23, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 24, _, _ => ⟨_, zenith_24, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 25, _, _ => ⟨_, zenith_25, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 26, _, _ => ⟨_, zenith_26, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 27, _, _ => ⟨_, zenith_27, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 28, _, _ => ⟨_, zenith_28, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 29, _, _ => ⟨_, zenith_29, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 30, _, _ => ⟨_, zenith_30, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 31, _, _ => ⟨_, zenith_31, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 32, _, _ => ⟨_, zenith_32, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 33, _, _ => ⟨_, zenith_33, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 34, _, _ => ⟨_, zenith_34, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 35, _, _ => ⟨_, zenith_35, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 36, _, _ => ⟨_, zenith_36, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 37, _, _ => ⟨_, zenith_37, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 38, _, _ => ⟨_, zenith_38, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 39, _, _ => ⟨_, zenith_39, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 40, _, _ => ⟨_, zenith_40, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 41, _, _ => ⟨_, zenith_41, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 42, _, _ => ⟨_, zenith_42, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 43, _, _ => ⟨_, zenith_43, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 44, _, _ => ⟨_, zenith_44, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 45, _, _ => ⟨_, zenith_45, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 46, _, _ => ⟨_, zenith_46, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 47, _, _ => ⟨_, zenith_47, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 48, _, _ => ⟨_, zenith_48, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 49, _, _ => ⟨_, zenith_49, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 50, _, _ => ⟨_, zenith_50, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 51, _, _ => ⟨_, zenith_51, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 52, _, _ => ⟨_, zenith_52, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 53, _, _ => ⟨_, zenith_53, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 54, _, _ => ⟨_, zenith_54, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 55, _, _ => ⟨_, zenith_55, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 56, _, _ => ⟨_, zenith_56, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 57, _, _ => ⟨_, zenith_57, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 58, _, _ => ⟨_, zenith_58, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 59, _, _ => ⟨_, zenith_59, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 60, _, _ => ⟨_, zenith_60, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 61, _, _ => ⟨_, zenith_61, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 62, _, _ => ⟨_, zenith_62, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 63, _, _ => ⟨_, zenith_63, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 64, _, _ => ⟨_, zenith_64, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 65, _, _ => ⟨_, zenith_65, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 66, _, _ => ⟨_, zenith_66, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 67, _, _ => ⟨_, zenith_67, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 68, _, _ => ⟨_, zenith_68, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 69, _, _ => ⟨_, zenith_69, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 70, _, _ => ⟨_, zenith_70, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 71, _, _ => ⟨_, zenith_71, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 72, _, _ => ⟨_, zenith_72, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 73, _, _ => ⟨_, zenith_73, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 74, _, _ => ⟨_, zenith_74, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 75, _, _ => ⟨_, zenith_75, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 76, _, _ => ⟨_, zenith_76, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 77, _, _ => ⟨_, zenith_77, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 78, _, _ => ⟨_, zenith_78, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 79, _, _ => ⟨_, zenith_79, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 80, _, _ => ⟨_, zenith_80, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 81, _, _ => ⟨_, zenith_81, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 82, _, _ => ⟨_, zenith_82, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 83, _, _ => ⟨_, zenith_83, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 84, _, _ => ⟨_, zenith_84, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 85, _, _ => ⟨_, zenith_85, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 86, _, _ => ⟨_, zenith_86, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 87, _, _ => ⟨_, zenith_87, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | 88, _, _ => ⟨_, zenith_88, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain, Closed], by decide, by simp [Term.Scoped], by decide, by decide⟩
  | n + 89, _, h => absurd h (by omega)

theorem zenith_core : Core zenith where
  levels := {
    count := by decide
    fresh := fun i h => Classical.byContradiction fun n => by
      have h : (3 : Int) ≤ i := h
      have := zenith_key n
      simp [zenithTable] at this
      omega
    den := fun i h => by
      have := zenith_key h
      simp [zenithTable] at this
      rcases this with rfl | rfl
      · exact ⟨.zero, zenith_level1, fun _ => trivial⟩
      · exact ⟨_, zenith_level2, fun _ => trivial⟩
    opened := fun i => by rw [zenith_empty (by decide)]; decide
    zero := by decide
    null := by decide
    plain := fun i _ => by simp [zenith_empty (a := "levelOpen") (by decide)] }
  nodeCount := by decide
  pairCount := by decide
  facts := fun i ⟨a, b⟩ => by
    have b : i < 89 := b
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
    exact zenith_facts n (by omega) (by omega)
  clean := fun i _ => zenith_empty (by decide) i
  pairHead := fun h => .inl (zenith_empty (by decide) h)
  pairNext := fun h _ => .inl (zenith_empty (by decide) h)

theorem zenith_rested : Rested zenith := by
  have n1 : zenith.scalar "nodeCount" = 89 := by decide
  have n2 : zenith.scalar "pairCount" = 1 := by decide
  have n3 : zenith.scalar "naturalCount" = 1 := by decide
  have n4 : zenith.scalar "limbCount" = 0 := by decide
  have n5 : zenith.scalar "levelCount" = 3 := by decide
  have n6 : zenith.scalar "temporaryBase" = 89 := by decide
  have n7 : zenith.scalar "loading" = 0 := by decide
  have n8 : zenith.scalar "cacheCount" = 0 := by decide
  have empty : ∀ a ∈ ["limbs", "naturalHead", "naturalNext", "naturalSize", "naturalStart", "temporaryHead", "temporaryNext", "nodeFree",
      "pairHead", "pairNext"] ++ cacheNames, zenithTable a = [] := by decide
  have z := fun a m => zenith_empty (empty a m)
  have nm := numerals_empty (s := { zenith with array := fun _ _ => 0 }) (fun _ _ => rfl) n3 n4
  have nu : Numerals zenith := (Unmoved.of (s := { zenith with array := fun _ _ => 0 }) (t := zenith) (by funext i; exact z _ (by decide) i)
    (by funext i; exact z _ (by decide) i) (by funext i; exact z _ (by decide) i) (by funext i; exact z _ (by decide) i)
    (by funext i; exact z _ (by decide) i) rfl rfl).numerals nm
  have emp : ∀ a ∈ cacheNames, ∀ i, zenith.array a i = 0 := fun a m => z a (List.mem_append_right _ m)
  have perm : ∀ h, Slot zenith (zenith.array "permanentTable" h) := lookIn_all (C := Slot zenith) (.inl rfl) (by unfold Slot Live; decide)
  exact ⟨zenith_core,
    ⟨perm, fun h => .inl (z _ (by decide) h), fun h _ _ => .inl (z _ (by decide) h), fun q => by omega, by omega⟩, nu,
    ⟨⟨fun a m i q => absurd (emp a m i) q, by omega⟩, ⟨by omega, Int.le_refl _, fun _ _ _ _ => rfl⟩,
      ⟨fun _ _ _ _ => rfl, fun i _ => z _ (by decide) i, ⟨fun h q => absurd (z _ (by decide) h) q, fun i a b => by omega⟩, by omega, by omega, n7, rfl⟩,
      ⟨⟨fun h q => absurd (z _ (by decide) h) q, fun p q => by have := q.1; have := q.2; omega⟩, by omega, by omega, Int.le_refl _, fun _ _ _ _ => rfl⟩,
      ⟨Int.le_refl _, fun _ _ _ _ => rfl, fun _ _ => rfl, fun j a b => by omega,
        ⟨z _ (by decide) 0, fun h q => absurd (z _ (by decide) h) q, fun j a b => by omega, fun i j a b c => by omega⟩, by omega, by omega, Int.le_refl _,
        fun h q => absurd (z _ (by decide) h) q, fun j a b => by omega, fun j a b => by rw [z _ (by decide), z _ (by decide)]; omega,
        fun j a b => by rw [z _ (by decide)]; omega, fun i j a b c => by omega, fun j a b => by omega⟩,
      ⟨by decide, by decide⟩⟩, fun h => z _ (by decide) h, emp, by decide⟩

theorem zenith_job {c} (h : zenith.array "constantJob" c ≠ 0) : c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 := by simpa [zenithTable] using zenith_key h
theorem zenith_kind {c} (h : zenith.array "constantKind" c ≠ 0) : c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 := by simpa [zenithTable] using zenith_key h

theorem zenith_late {c} (h : Earlier zenith c) : False := by
  rcases zenith_job h.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd h.2 (by decide)

theorem zenith_family {c} (h : zenith.array "constantKind" c = 6) : c = 5 ∨ c = 10 := by
  rcases zenith_kind (c := c) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd h (by decide) | exact .inl rfl | exact .inr rfl

theorem zenith_filed : Filed bare zenith where
  rested := zenith_rested
  zeroed := zenith_empty (by decide)
  stamps i := by rw [zenith_empty (by decide)]; decide
  epoch := by decide
  limit := by decide
  cost := by decide
  positive := by decide
  epochs := by decide
  unfolded i := by rw [zenith_empty (by decide)]; decide
  idle i := by rw [zenith_empty (by decide)]; decide
  stage c h := by rcases zenith_job h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  typed c := by
    refine ⟨⟨[], by rw [zenith_empty (by decide)]; exact .nil⟩, ?_⟩
    by_cases e : zenith.array "constantType" c = 0
    · exact .inl e
    · have : c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 := by simpa [zenithTable] using zenith_key e
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inr ⟨_, zenith_3⟩
      · exact .inr ⟨_, zenith_8⟩
      · exact .inr ⟨_, zenith_11⟩
      · exact .inr ⟨_, zenith_35⟩
      · exact .inr ⟨_, zenith_1⟩
      · exact .inr ⟨_, zenith_1⟩
      · exact .inr ⟨_, zenith_59⟩
      · exact .inr ⟨_, zenith_60⟩
      · exact .inr ⟨_, zenith_74⟩
  listed k := by rw [zenith_empty (by decide)]; decide
  stated c h := (zenith_late h).elim
  kinds h := by simp [bare] at h
  unnamed h := by simp [bare] at h
  special k _ h := zenith_late h
  names k m a b h := by rw [zenith_empty (by decide)] at h; subst h; simp at m
  count c _ := lookIn_all (l := zenithTable "constructorParameters") (C := fun x => 0 ≤ x ∧ x < 2 ^ 60) (by decide) (by decide) c
  bounds c h := by
    rcases zenith_kind (c := c) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact absurd h (by decide)
      | exact ⟨0, 1, 2, 0, by decide, by decide, by decide, by decide, by decide, by decide⟩
      | exact ⟨1, 1, 2, 0, by decide, by decide, by decide, by decide, by decide, by decide⟩
  family c h := absurd (zenith_empty (by decide) c) h
  ruled c k h := (zenith_late h.visible).elim
  singled c _ h q := zenith_late ⟨h, q.2⟩
  cached i h := by rw [zenith_empty (by decide)] at h; exact absurd h (by decide)
  proposition := zenith_1
  one := zenith_level2

theorem Under.height {t k b} (u : Under t k b) : k + b.height ≤ t.height := by
  induction u with
  | none => omega
  | some _ ih => simp only [Term.height] at ih; omega

theorem zenith_moved {k i m} (h : Holds zenith i m) : Holds (atJob zenith k) i m := by
  have c : ∀ x, x ≠ "currentDeclaration" → (atJob zenith k).scalar x = zenith.scalar x := fun x q => set_other _ q
  have w := stores_keep (t := atJob zenith k) zenith_core zenith_rested.tables (fun _ _ => rfl) fun x m => c x (by revert x; decide)
  exact w.2.2.holds h

theorem zenith_nonzero {a : String} {c : Int} {k : Int} (h : zenith.array a c = k) (n : k ≠ 0) : zenith.array a c ≠ 0 := h ▸ n

theorem zenith_unlisted {n : Nat} : ∀ k ∈ [1, 2, 3, 21, 22], zenith.array "knownName" k ≠ ((n + 1 : Nat) : Int) := fun k _ => by
  rw [zenith_empty (by decide)]; omega

/-- The types of the constructors of the constant 5. -/
def zenithFormOne (i : Nat) : Expr := if i = 0 then (.pi (.sort .zero) (.pi (.bvar 0) (.app (.const 5 []) (.bvar 1)))) else (.pi (.sort .zero) (.pi (.app (.const 5 []) (.bvar 0)) (.app (.const 5 []) (.bvar 1))))

/-- The type of the recursor 8. -/
def zenithShapeOne : Expr := (.pi (.sort .zero) (.pi (.pi (.app (.const 5 []) (.bvar 0)) (.sort .zero)) (.pi (.pi (.bvar 1) (.app (.bvar 1) (.app (.app (.const 6 []) (.bvar 2)) (.bvar 0)))) (.pi (.pi (.app (.const 5 []) (.bvar 2)) (.pi (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (.app (.const 7 []) (.bvar 4)) (.bvar 1))))) (.pi (.app (.const 5 []) (.bvar 3)) (.app (.bvar 3) (.bvar 0)))))))

theorem zenith_cohortOne : Cohort bare (atJob zenith 1) 5 [] 0 1 1 (fun _ => 2) (fun _ => 5) (fun _ => (.pi (.sort .zero) (.sort .zero))) (fun _ => 2) (fun _ i => 6 + i) (fun _ => zenithFormOne)
    (fun _ => 8) (fun _ => []) (fun _ => zenithShapeOne) 2 where
  grouped := {
    head := by decide
    kind := by decide
    first := by decide
    levels := .nil
    listed := ⟨by decide, by decide, by decide, by decide, fun j q => by
      obtain rfl : j = 0 := by omega
      decide, fun j q => by decide⟩
    parameters := by decide
    few := by decide
    families := fun j q => by
      obtain rfl : j = 0 := by omega
      exact ⟨by decide, _, zenith_moved zenith_3, rfl, (.pi (.sort _) (.sort _))⟩ }
  loaded := {
    family := fun j q => ⟨by decide, by decide, .inl (by decide), by decide, zenith_unlisted⟩
    makers := fun j q => ⟨by decide, by decide, by decide, by decide⟩
    total := by decide
    first := fun c h k => by
      rcases zenith_job (c := c) (zenith_nonzero h (by decide)) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | exact absurd h (by decide)
        | exact absurd k (by decide)
        | exact ⟨0, by omega, rfl⟩
    valueless := fun c h => by
      rcases zenith_job (c := c) (zenith_nonzero h (by decide)) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | exact absurd h (by decide)
        | decide
    types := fun j i _ h => by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact ⟨by decide, _, zenith_moved zenith_8, rfl, (.pi (.sort _) (.pi (.var (by decide)) (.app (.const _ _) (.var (by decide)))))⟩
      · exact ⟨by decide, _, zenith_moved zenith_11, rfl, (.pi (.sort _) (.pi (.app (.const _ _) (.var (by decide))) (.app (.const _ _) (.var (by decide)))))⟩ }
  distinct i j a b := by omega
  fresh _ _ := rfl
  apart := by decide
  new j i _ h := by
    have h : i < 2 := h
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> exact ⟨rfl, by decide⟩
  stocked c h := by rcases zenith_family h with rfl | rfl <;> decide
  current j q := by unfold Current; decide
  counts := lookIn_all (C := (· ≤ ((2 : Nat) : Int))) (by decide) (by decide)
  size := by decide
  recursors := by decide
  makers := {
    kinds := fun j i _ h => by
      have h : i < 2 := h
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> exact ⟨by decide, by decide, by decide, zenith_unlisted⟩
    second := fun c h k => by
      rcases zenith_job (c := c) (zenith_nonzero h (by decide)) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | exact absurd h (by decide)
        | exact absurd k (by decide)
        | exact .inl ⟨0, by omega, rfl⟩
        | exact .inr ⟨0, 0, by omega, by decide, rfl⟩
        | exact .inr ⟨0, 1, by omega, by decide, rfl⟩ }
  sites i h := by
    have h : (i : Int) < 1 := h
    obtain rfl : i = 0 := by omega
    refine ⟨_, zenith_moved zenith_35, fun k b u => ?_, by decide, by decide, by decide⟩
    have := u.height
    have : Term.height (.pi (.sort .zero) (.pi (.pi (.app (.const 5 []) (.var 0)) (.sort .zero)) (.pi (.pi (.var 1) (.app (.var 1) (.app (.app (.const 6 []) (.var 2)) (.var 0)))) (.pi (.pi (.app (.const 5 []) (.var 2)) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.app (.const 7 []) (.var 4)) (.var 1))))) (.pi (.app (.const 5 []) (.var 3)) (.app (.var 3) (.var 0))))))) = 9 := by decide
    omega
  kept := {
    listed := fun i h => by
      obtain rfl : i = 0 := by omega
      decide
    facts := fun _ _ => ⟨by decide, by decide, by decide, by decide, zenith_unlisted⟩
    entries := fun _ _ => ⟨_, ⟨.nil, .nil, zenith_moved zenith_35⟩, rfl, (.pi (.sort _) (.pi (.pi (.app (.const _ _) (.var (by decide))) (.sort _)) (.pi (.pi (.var (by decide)) (.app (.var (by decide)) (.app (.app (.const _ _) (.var (by decide))) (.var (by decide))))) (.pi (.pi (.app (.const _ _) (.var (by decide))) (.pi (.app (.var (by decide)) (.var (by decide))) (.app (.var (by decide)) (.app (.app (.const _ _) (.var (by decide))) (.var (by decide)))))) (.pi (.app (.const _ _) (.var (by decide))) (.app (.var (by decide)) (.var (by decide))))))))⟩
    apart := fun i j _ _ => by omega
    third := fun c h a b => by
      rcases zenith_job (c := c) (zenith_nonzero h (by decide)) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | exact absurd h (by decide)
        | exact absurd a (by decide)
        | exact ⟨0, by omega, rfl⟩ }
  rules := {
    low := fun _ _ => by decide
    value := fun _ k _ h => by
      have h : (k : Int) < 2 := h
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact ⟨_, _, zenith_moved zenith_40, rfl, (.lam (.sort _) (.lam (.pi (.app (.const _ _) (.var (by decide))) (.sort _)) (.lam (.pi (.var (by decide)) (.app (.var (by decide)) (.app (.app (.const _ _) (.var (by decide))) (.var (by decide))))) (.lam (.pi (.app (.const _ _) (.var (by decide))) (.pi (.app (.var (by decide)) (.var (by decide))) (.app (.var (by decide)) (.app (.app (.const _ _) (.var (by decide))) (.var (by decide)))))) (.lam (.var (by decide)) (.app (.var (by decide)) (.var (by decide)))))))), by decide⟩
      · exact ⟨_, _, zenith_moved zenith_53, rfl, (.lam (.sort _) (.lam (.pi (.app (.const _ _) (.var (by decide))) (.sort _)) (.lam (.pi (.var (by decide)) (.app (.var (by decide)) (.app (.app (.const _ _) (.var (by decide))) (.var (by decide))))) (.lam (.pi (.app (.const _ _) (.var (by decide))) (.pi (.app (.var (by decide)) (.var (by decide))) (.app (.var (by decide)) (.app (.app (.const _ _) (.var (by decide))) (.var (by decide)))))) (.lam (.app (.const _ _) (.var (by decide))) (.app (.app (.var (by decide)) (.var (by decide))) (.app (.app (.app (.app (.app (.const _ _) (.var (by decide))) (.var (by decide))) (.var (by decide))) (.var (by decide))) (.var (by decide))))))))), by decide⟩
    place := fun k h => by
      have h : zenith.array "constantKind" k = 7 := h
      rcases zenith_kind (c := k) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide }
  last d h := by
    rcases zenith_job (c := d) (zenith_nonzero h (by decide)) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact absurd h (by decide)
      | decide
  flat _ _ := by decide

/-- The constants of the first declaration. -/
def zenithFirst : World := bare.group [] 1 (fun _ => 2) (fun _ => 5) (fun _ => (.pi (.sort .zero) (.sort .zero))) (fun _ i => 6 + i) (fun _ => zenithFormOne) (fun _ => 8) (fun _ => []) (fun _ => zenithShapeOne)

theorem zenith_pending : Pending zenithFirst (atJob zenith 2) 9 [] 2 (.sort .zero) (.pi (.sort .zero) (.pi (.var 0) (.var 1))) (.sort .zero) (.pi (.sort .zero) (.pi (.bvar 0) (.bvar 1))) where
  name := by decide
  kind := by decide
  sort := .inl rfl
  job := by decide
  alone d h := by
    rcases zenith_job (c := d) (zenith_nonzero h (by decide)) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | rfl
      | exact absurd h (by decide)
  tag := by decide
  unlisted := zenith_unlisted
  unknown := by decide
  levels := .nil
  type := zenith_moved zenith_1
  value := zenith_moved zenith_55
  closedType := rfl
  closedValue := rfl
  seesType := (.sort _)
  seesValue := (.pi (.sort _) (.pi (.var (by decide)) (.var (by decide))))
  fresh := rfl
  small := by decide

/-- The constants of the first two declarations. -/
def zenithSecond : World := zenithFirst.define 9 [] (.sort .zero) (.pi (.sort .zero) (.pi (.bvar 0) (.bvar 1)))

/-- The types of the constructors of the constant 10. -/
def zenithFormTwo (i : Nat) : Expr := if i = 0 then (.pi (.app (.const 5 []) (.const 9 [])) (.const 10 [])) else (.pi (.const 10 []) (.const 10 []))

/-- The type of the recursor 13. -/
def zenithShapeTwo : Expr := (.pi (.pi (.const 10 []) (.sort .zero)) (.pi (.pi (.app (.const 5 []) (.const 9 [])) (.app (.bvar 1) (.app (.const 11 []) (.bvar 0)))) (.pi (.pi (.const 10 []) (.pi (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (.const 12 []) (.bvar 1))))) (.pi (.const 10 []) (.app (.bvar 3) (.bvar 0))))))

theorem zenith_cohortTwo : Cohort zenithSecond (atJob zenith 3) 10 [] 4 1 0 (fun _ => 2) (fun _ => 10) (fun _ => (.sort .zero)) (fun _ => 6) (fun _ i => 11 + i) (fun _ => zenithFormTwo)
    (fun _ => 13) (fun _ => []) (fun _ => zenithShapeTwo) 2 where
  grouped := {
    head := by decide
    kind := by decide
    first := by decide
    levels := .nil
    listed := ⟨by decide, by decide, by decide, by decide, fun j q => by
      obtain rfl : j = 0 := by omega
      decide, fun j q => by decide⟩
    parameters := by decide
    few := by decide
    families := fun j q => by
      obtain rfl : j = 0 := by omega
      exact ⟨by decide, _, zenith_moved zenith_1, rfl, (.sort _)⟩ }
  loaded := {
    family := fun j q => ⟨by decide, by decide, .inl (by decide), by decide, zenith_unlisted⟩
    makers := fun j q => ⟨by decide, by decide, by decide, by decide⟩
    total := by decide
    first := fun c h k => by
      rcases zenith_job (c := c) (zenith_nonzero h (by decide)) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | exact absurd h (by decide)
        | exact absurd k (by decide)
        | exact ⟨0, by omega, rfl⟩
    valueless := fun c h => by
      rcases zenith_job (c := c) (zenith_nonzero h (by decide)) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | exact absurd h (by decide)
        | decide
    types := fun j i _ h => by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact ⟨by decide, _, zenith_moved zenith_59, rfl, (.pi (.app (.const _ _) (.const _ _)) (.const _ _))⟩
      · exact ⟨by decide, _, zenith_moved zenith_60, rfl, (.pi (.const _ _) (.const _ _))⟩ }
  distinct i j a b := by omega
  fresh _ _ := rfl
  apart := by decide
  new j i _ h := by
    have h : i < 2 := h
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> exact ⟨rfl, by decide⟩
  stocked c h := by rcases zenith_family h with rfl | rfl <;> decide
  current j q := by unfold Current; decide
  counts := lookIn_all (C := (· ≤ ((2 : Nat) : Int))) (by decide) (by decide)
  size := by decide
  recursors := by decide
  makers := {
    kinds := fun j i _ h => by
      have h : i < 2 := h
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> exact ⟨by decide, by decide, by decide, zenith_unlisted⟩
    second := fun c h k => by
      rcases zenith_job (c := c) (zenith_nonzero h (by decide)) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | exact absurd h (by decide)
        | exact absurd k (by decide)
        | exact .inl ⟨0, by omega, rfl⟩
        | exact .inr ⟨0, 0, by omega, by decide, rfl⟩
        | exact .inr ⟨0, 1, by omega, by decide, rfl⟩ }
  sites i h := by
    have h : (i : Int) < 1 := h
    obtain rfl : i = 0 := by omega
    refine ⟨_, zenith_moved zenith_74, fun k b u => ?_, by decide, by decide, by decide⟩
    have := u.height
    have : Term.height (.pi (.pi (.const 10 []) (.sort .zero)) (.pi (.pi (.app (.const 5 []) (.const 9 [])) (.app (.var 1) (.app (.const 11 []) (.var 0)))) (.pi (.pi (.const 10 []) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.const 12 []) (.var 1))))) (.pi (.const 10 []) (.app (.var 3) (.var 0)))))) = 7 := by decide
    omega
  kept := {
    listed := fun i h => by
      obtain rfl : i = 0 := by omega
      decide
    facts := fun _ _ => ⟨by decide, by decide, by decide, by decide, zenith_unlisted⟩
    entries := fun _ _ => ⟨_, ⟨.nil, .nil, zenith_moved zenith_74⟩, rfl, (.pi (.pi (.const _ _) (.sort _)) (.pi (.pi (.app (.const _ _) (.const _ _)) (.app (.var (by decide)) (.app (.const _ _) (.var (by decide))))) (.pi (.pi (.const _ _) (.pi (.app (.var (by decide)) (.var (by decide))) (.app (.var (by decide)) (.app (.const _ _) (.var (by decide)))))) (.pi (.const _ _) (.app (.var (by decide)) (.var (by decide)))))))⟩
    apart := fun i j _ _ => by omega
    third := fun c h a b => by
      rcases zenith_job (c := c) (zenith_nonzero h (by decide)) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | exact absurd h (by decide)
        | exact absurd a (by decide)
        | exact ⟨0, by omega, rfl⟩ }
  rules := {
    low := fun _ _ => by decide
    value := fun _ k _ h => by
      have h : (k : Int) < 2 := h
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact ⟨_, _, zenith_moved zenith_78, rfl, (.lam (.pi (.const _ _) (.sort _)) (.lam (.pi (.app (.const _ _) (.const _ _)) (.app (.var (by decide)) (.app (.const _ _) (.var (by decide))))) (.lam (.pi (.const _ _) (.pi (.app (.var (by decide)) (.var (by decide))) (.app (.var (by decide)) (.app (.const _ _) (.var (by decide)))))) (.lam (.app (.const _ _) (.const _ _)) (.app (.var (by decide)) (.var (by decide))))))), by decide⟩
      · exact ⟨_, _, zenith_moved zenith_88, rfl, (.lam (.pi (.const _ _) (.sort _)) (.lam (.pi (.app (.const _ _) (.const _ _)) (.app (.var (by decide)) (.app (.const _ _) (.var (by decide))))) (.lam (.pi (.const _ _) (.pi (.app (.var (by decide)) (.var (by decide))) (.app (.var (by decide)) (.app (.const _ _) (.var (by decide)))))) (.lam (.const _ _) (.app (.app (.var (by decide)) (.var (by decide))) (.app (.app (.app (.app (.const _ _) (.var (by decide))) (.var (by decide))) (.var (by decide))) (.var (by decide)))))))), by decide⟩
    place := fun k h => by
      have h : zenith.array "constantKind" k = 7 := h
      rcases zenith_kind (c := k) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide }
  last d h := by
    rcases zenith_job (c := d) (zenith_nonzero h (by decide)) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact absurd h (by decide)
      | decide
  flat _ _ := by decide

/-- The constants of the file. -/
def zenithWorld : World :=
  zenithSecond.group [] 1 (fun _ => 2) (fun _ => 10) (fun _ => .sort .zero) (fun _ i => 11 + i) (fun _ => zenithFormTwo) (fun _ => 13) (fun _ => []) (fun _ => zenithShapeTwo)

theorem zenith_script : Script zenith bare 3 zenithWorld :=
  .group (.define (.group .none zenith_cohortOne) zenith_pending) zenith_cohortTwo

/-- One turn of the job loop. -/
def zenithStep (s : State) : Option State := (callBy program 2000 60 "check_declaration" [] s).bind fun p => (callBy program 2000 60 "release" [] p.2).bind fun q =>
  if s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuelLimit" + 2 ^ 60 ≤ 2 ^ 61 ∧ q.2.scalar "walkEpoch" + 2 ^ 32 * q.2.scalar "fuelLimit" ≤ 2 ^ 61 then some (following q.2) else none

theorem zenith_turn {s0 s w : State} {n} (l : Loops s0 n s) (h : zenithStep s = some w) : Loops s0 (n + 1) w := by
  simp only [zenithStep, Option.bind_eq_some_iff] at h
  obtain ⟨⟨a, u⟩, e, ⟨b, r⟩, e', h⟩ := h
  split at h
  · rename_i c
    cases h
    refine .turn l c.1 (call_of e) (call_of e') ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨fun _ _ => rfl, fun x q => ?_⟩, by simp [following]⟩ (by simpa [following] using c.2)
    exact set_other _ (by rintro rfl; revert q; decide)
  · cases h

/-- The state after the loader, with one worker. -/
def zenithLoaded : State := { zenith with scalar := set zenith.scalar "workers" 1 }

theorem zenith_based : Outside [] regionCounts zenith (based zenithLoaded) := by
  refine ⟨fun _ _ => rfl, fun x q => ?_⟩
  have w : x ≠ "workers" := by rintro rfl; exact q (by decide)
  have e : ∀ y, y ≠ "workers" → zenithLoaded.scalar y = zenith.scalar y := fun y h => set_other _ h
  simp only [based, set]
  split
  · rename_i h; subst h; rw [e _ (by decide)]; decide
  · split
    · rename_i h; subst h; rw [e _ (by decide)]; decide
    · split
      · rename_i h; subst h; rw [e _ (by decide)]; decide
      · exact e x w

theorem zenith_startable : Startable zenithLoaded := ⟨by decide, by decide⟩

theorem three_steps {f : State → Option State} {o : Option (Int × State)} (h : (((o.bind fun p => f p.2).bind f).bind f).isSome = true) :
    ∃ a s u v w, o = some (a, s) ∧ f s = some u ∧ f u = some v ∧ f v = some w := by
  obtain ⟨w, h⟩ := Option.isSome_iff_exists.1 h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨v, ⟨u, ⟨⟨a, s⟩, e, x⟩, y⟩, z⟩ := h
  exact ⟨a, s, u, v, w, e, x, y, z⟩

theorem zenith_runs :
    ((((callBy program 2000 60 "start_worker" [0] zenithLoaded).bind fun p => zenithStep p.2).bind zenithStep).bind zenithStep).isSome = true := by decide +kernel

/-- The real functions start the worker and accept the three declarations. -/
theorem zenith_loops : ∃ a u w, call program 60 "start_worker" [0] zenithLoaded = some (a, u) ∧ Loops u 3 w :=
  let ⟨a, s, _, _, w, e, x, y, z⟩ := three_steps (f := zenithStep) zenith_runs
  ⟨a, s, w, call_of e, zenith_turn (zenith_turn (zenith_turn .none x) y) z⟩

/-- The theorem for worker 0 applies to this file. The only open assumptions are the properties of the type theory. -/
theorem zenith_sound (theory : ∀ V, Assembled V → Basis V ∧ ∀ us, Present V us) :
    ∃ W, W.constants = zenithWorld.constants ∧ Assembled W ∧ Typed W ∧ ∃ w, Filed W w := by
  obtain ⟨_, _, w, e, l⟩ := zenith_loops
  obtain ⟨f, g⟩ := zenith_filed.region zenith_based
  have p := zenith_script.moved f g (fun a _ => zenith_based.arrays a (by simp)) (zenith_based.scalars _ (by decide))
  obtain ⟨W, a, b, c, d⟩ := worker_sound theory zenith_startable f p e l
  exact ⟨W, a, b, c, w, d⟩
end Lanoda.Shell
