module
public import ProofPool.NbE.AdjointND.Modes

/-! Usage tracking -/
public section

@[grind]
inductive Usage where
| ue | uo

namespace Usage
open ModeSpec

variable {Mode : Type u} [ModeSpec Mode]

@[grind]
inductive Split : Mode → TernaryRel Usage where
| ue_r  : Split m r  ue r
| uo_ue : Split m uo uo ue
| uo_uo : admits .Wk m → Split m uo uo uo

@[expose]
notation:36 r:36 " ≡ " r0:36 " ⋈⟨ " m " ⟩ " r1:36 => Split m r r0 r1

namespace Split
variable {m : Mode}

theorem id_left : r ≡ ue ⋈⟨ m ⟩ r := by constructor
theorem id_right : r ≡ r ⋈⟨ m ⟩ ue := by rcases r <;> constructor

@[simp]
theorem comm :
  r ≡ r0 ⋈⟨ m ⟩ r1 →
  r ≡ r1 ⋈⟨ m ⟩ r0
:= by
  rintro ⟨⟩ <;> grind

@[simp]
theorem assoc_left :
  r ≡ r0 ⋈⟨ m ⟩ r1 →
  r1 ≡ r2 ⋈⟨ m ⟩ r3 →
  ∃ r0', r ≡ r0' ⋈⟨ m ⟩ r3 ∧ r0' ≡ r0 ⋈⟨ m ⟩ r2
:= by
  rintro ⟨⟩ ⟨⟩
  all_goals
    refine ⟨_, ?_, by solve_by_elim⟩; solve_by_elim

@[simp]
theorem assoc_right :
  r ≡ r0 ⋈⟨ m ⟩ r1 →
  r0 ≡ r2 ⋈⟨ m ⟩ r3 →
  ∃ r1', r ≡ r2 ⋈⟨ m ⟩ r1' ∧ r1' ≡ r3 ⋈⟨ m ⟩ r1
:= by
  rintro ⟨⟩ ⟨⟩
  all_goals
    refine ⟨_, ?_, by solve_by_elim⟩; solve_by_elim

@[simp]
theorem rotate_left :
  r ≡ r0 ⋈⟨ m ⟩ r1 →
  r1 ≡ r2 ⋈⟨ m ⟩ r3 →
  ∃ r4, r ≡ r2 ⋈⟨ m ⟩ r4 ∧ r4 ≡ r3 ⋈⟨ m ⟩ r0
:= by
  intros
  apply assoc_right ?left ?right
  case right => assumption
  case left  => solve_by_elim [comm]

@[simp]
theorem rotate_right :
  r ≡ r0 ⋈⟨ m ⟩ r1 →
  r0 ≡ r2 ⋈⟨ m ⟩ r3 →
  ∃ r4, r ≡ r4 ⋈⟨ m ⟩ r3 ∧ r4 ≡ r1 ⋈⟨ m ⟩ r2
:= by
  intros
  apply assoc_left ?left ?right
  case right => assumption
  case left  => apply_rules [comm]

theorem eq_elim : ∀ {P : UnaryRel Usage},
  r ≡ r0 ⋈⟨ m ⟩ r1 →
  (r = r0 → P r) →
  (r = r1 → P r) →
  P r
:= by
  intros _ hSpl heq0 heq1
  rcases hSpl <;> simp_all
end Split
end Usage
end
