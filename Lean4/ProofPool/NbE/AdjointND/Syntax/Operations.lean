module

public import ProofPool.NbE.AdjointND.Syntax.Defs

/-! Operations on syntactic objects -/
public section

variable {Mode : Type u}

namespace AContext
open ModeSpec

@[expose, simp]
def collapse : AContext Mode → AContext Mode := List.map (fun ⟨m, _, S⟩ => ⟨m, .ue, S⟩)

variable [ModeSpec Mode]

inductive Flex : UnaryRel (AContext Mode) where
| nil  : Flex []
| cons : (r = .uo → admits .Wk m) →
         Flex Γ →
         -------------------------
         Flex (⟨m, r, S⟩ :: Γ)

inductive Split : TernaryRel (AContext Mode) where
| nil  : Split [] [] []
| cons : r ≡ r0 ⋈⟨ m ⟩ r1 →
         Split Γ Γ0 Γ1 →
         -------------------------------------------------------------
         Split (⟨m, r, S⟩ :: Γ) (⟨m, r0, S⟩ :: Γ0) (⟨m, r1, S⟩ :: Γ1)

@[expose]
notation:36 Γ:36 " ≡ " Γ0:36 " ⋈ " Γ1:36 => Split Γ Γ0 Γ1

variable {Γ Γ0 Γ1 Γ2 Γ3 : AContext Mode}
variable {m n : Mode}

namespace Split
@[simp]
theorem id_left : Γ ≡ Γ.collapse ⋈ Γ := by
  induction Γ <;> solve_by_elim

@[simp]
theorem id_right : Γ ≡ Γ ⋈ Γ.collapse := by
  induction Γ <;> solve_by_elim [Usage.Split.id_right]

@[simp]
theorem comm :
  Γ ≡ Γ0 ⋈ Γ1 →
  Γ ≡ Γ1 ⋈ Γ0
:= by
  intros hSpl
  induction hSpl <;> constructor <;> simp_all

@[simp]
theorem assoc_left :
  Γ ≡ Γ0 ⋈ Γ1 →
  Γ1 ≡ Γ2 ⋈ Γ3 →
  ∃ Γ0', Γ ≡ Γ0' ⋈ Γ3 ∧ Γ0' ≡ Γ0 ⋈ Γ2
:= by
  intro hSpl hSpl1
  induction hSpl generalizing Γ2 Γ3 <;> rcases hSpl1
  case nil                 => solve_by_elim
  case cons ih _ _ _ _ _ _ =>
    obtain ⟨_, _, _⟩ := ih (by assumption)
    obtain ⟨_, _, _⟩ := by apply Usage.Split.assoc_left (Mode := Mode) <;> solve_by_elim
    refine ⟨_, ?_, by solve_by_elim⟩; solve_by_elim

@[simp]
theorem assoc_right :
  Γ ≡ Γ0 ⋈ Γ1 →
  Γ0 ≡ Γ2 ⋈ Γ3 →
  ∃ Γ1', Γ ≡ Γ2 ⋈ Γ1' ∧ Γ1' ≡ Γ3 ⋈ Γ1
:= by
  intro hSpl hSpl0
  induction hSpl generalizing Γ2 Γ3 <;> rcases hSpl0
  case nil                 => solve_by_elim
  case cons ih _ _ _ _ _ _ =>
    obtain ⟨_, _, _⟩ := ih (by assumption)
    obtain ⟨_, _, _⟩ := by apply Usage.Split.assoc_right (Mode := Mode) <;> solve_by_elim
    refine ⟨_, ?_, by solve_by_elim⟩; solve_by_elim

@[simp]
theorem rotate_left :
  Γ ≡ Γ0 ⋈ Γ1 →
  Γ1 ≡ Γ2 ⋈ Γ3 →
  ∃ Γ4, Γ ≡ Γ2 ⋈ Γ4 ∧ Γ4 ≡ Γ3 ⋈ Γ0
:= by
  intros
  refine assoc_right ?_ (by assumption)
  solve_by_elim [comm]

@[simp]
theorem rotate_right :
  Γ ≡ Γ0 ⋈ Γ1 →
  Γ0 ≡ Γ2 ⋈ Γ3 →
  ∃ Γ4, Γ ≡ Γ4 ⋈ Γ3 ∧ Γ4 ≡ Γ1 ⋈ Γ2
:= by
  intros
  refine assoc_left ?_ (by assumption)
  solve_by_elim [comm]
end Split

@[expose, simp]
def Le (m : Mode) (Γ : AContext Mode) : Prop :=
  ∀ ⦃n r S⦄, ⟨n, r, S⟩ ∈ Γ → r = .uo → m ≤ n

@[expose]
notation:36 m:36 " ⊑ " Γ:36 => Le m Γ

@[expose]
notation:36 Γ:36 " ⊒ " m:36 => Le m Γ

namespace Le
@[simp]
theorem nil : [] ⊒ m := by simp_all

@[simp]
theorem cons : (r = .uo → n ≥ m) → Γ ⊒ m → ⟨n, r, S⟩ :: Γ ⊒ m := by
  intros _ _ _ _ _ ih
  simp_all only [Le, List.mem_cons]
  cases ih <;> (subst_eqs; solve_by_elim)

@[simp]
theorem cons' : Γ ⊒ m → ⟨n, .ue, S⟩ :: Γ ⊒ m := cons (fun _ ↦ by contradiction)

theorem cons_invert :
  ⟨n, r, S⟩ :: Γ ⊒ m →
  (r = .uo → n ≥ m) ∧ Γ ⊒ m
:= by
  intros
  simp_all only [Le, List.mem_cons]
  and_intros <;> intros
  · solve_by_elim
  · apply_assumption
    · right; assumption
    · assumption

theorem cons2_invert :
  ⟨n1, r1, S1⟩ :: ⟨n0, r0, S0⟩ :: Γ ⊒ m →
  (r1 = .uo → n1 ≥ m) ∧ (r0 = .uo → n0 ≥ m) ∧ Γ ⊒ m
:= by
  intros
  apply And.imp (fun h ↦ h) ?_ (by apply cons_invert <;> assumption)
  apply cons_invert

theorem induct
    (m : Mode)
    (motive : ∀ Γ, UnaryRel (Γ ⊒ m))
    (nil : motive [] (by apply nil))
    (cons : ∀ {n r S Γ},
      (hge : r = .uo → n ≥ m) →
      (hGe : Γ ⊒ m) →
      motive Γ hGe →
      motive (⟨n, r, S⟩ :: Γ) (by solve_by_elim [cons]))
    (Γ : AContext Mode)
    (hGe : Γ ⊒ m) :
  motive Γ hGe
:= by
  induction Γ
  next          => assumption
  next head _ _ =>
    replace ⟨hGe , _⟩ := cons_invert hGe
    have ⟨_, _, _⟩ := head
    solve_by_elim [cons]

@[simp]
theorem collapse : Γ.collapse ⊒ m := by
  intros _ _ _ hIn _
  simp_all

@[simp]
theorem trans : Γ ⊒ m → m ≥ n → Γ ⊒ n := by
  intros hGe _
  have : ∀ l, l ≥ m → l ≥ n := by intros; trans <;> assumption
  induction Γ, hGe using induct m with
  | nil      => simp
  | cons hge =>
    apply cons (fun _ ↦ ?_) (by assumption)
    solve_by_elim
end Le

@[simp]
theorem Admit_Wk_Le_implies_Flex :
  admits .Wk m → Γ ⊒ m → Flex Γ
:= by
  intros hWk hGe
  induction Γ, hGe using Le.induct m
  next         => solve_by_elim
  next hge _ _ =>
    constructor; on_goal 2 => assumption
    intro; solve_by_elim [admits_mono]

@[simp]
theorem Split_Flex_implies_Flex :
  Γ ≡ Γ0 ⋈ Γ1 → Flex Γ0 → Flex Γ1 → Flex Γ
:= by
  intros hSpl h0 h1
  induction hSpl
  next              => assumption
  next hSplHead _ _ =>
    rcases h0
    rcases h1
    rcases hSplHead <;> solve_by_elim

@[simp]
theorem Split_Le_implies_Le :
  Γ ≡ Γ0 ⋈ Γ1 → Γ0 ⊒ m → Γ1 ⊒ m → Γ ⊒ m
:= by
  intros hSpl h0 h1
  induction hSpl
  next              => assumption
  next hSplHead _ _ =>
    have ⟨_, _⟩ := Le.cons_invert h0
    have ⟨_, _⟩ := Le.cons_invert h1
    rcases hSplHead <;> solve_by_elim [Le.cons]

@[simp]
theorem Le_implies_Split_Le :
  Γ ≡ Γ0 ⋈ Γ1 → Γ ⊒ m → Γ0 ⊒ m ∧ Γ1 ⊒ m
:= by
  intros hSpl h
  induction hSpl
  next              => solve_by_elim
  next hSplHead _ _ =>
    have ⟨_, _⟩ := Le.cons_invert h
    and_intros
    all_goals
      obtain ⟨_, _⟩ := imp_and.mp (by assumption)
      rcases hSplHead <;> solve_by_elim [Le.cons, Le.cons']
end AContext
end
