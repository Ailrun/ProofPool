module

public import ProofPool.NbE.AdjointND.Syntax.Defs

/-! Operations on syntactic objects -/
public section

variable {Mode : Type u} [ModeSpec Mode]

namespace AType

/--
# Note on `down`

Instead of defining a separate down-shift modality,
here we use a more general `tensor` type to capture
the modality. Specifically, `tensor n m S (one m)`
is the encoding of `down S`.
-/
@[simp]
abbrev down (n m : Mode) S := tensor n m S (one m)
end AType

namespace ASubst
@[simp]
abbrev single (M : ATerm (Mode := Mode)) : ASubst (Mode := Mode) :=
  extend M .id
end ASubst

namespace AContext
open ModeSpec

inductive Flex : AContext (Mode := Mode) → Prop where
| nil  : Flex []
| cons : admits .Wk m ∨ r ≠ .uo →
         Flex Γ →
         -------------------------
         Flex (⟨m, r, S⟩ :: Γ)

inductive Split : TernaryRel (AContext (Mode := Mode)) where
| nil  : Split [] [] []
| cons : r ≡ r0 ⋈⟨ m ⟩ r1 →
         Split Γ Γ0 Γ1 →
         -------------------------------------------------------------
         Split (⟨m, r, S⟩ :: Γ) (⟨m, r0, S⟩ :: Γ0) (⟨m, r1, S⟩ :: Γ1)

@[expose]
notation:36 Γ:36 " ≡ " Γ0:36 " ⋈ " Γ1:36 => Split Γ Γ0 Γ1

namespace Split
variable {Γ Γ0 Γ1 Γ2 Γ3 : AContext (Mode := Mode)}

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
  apply assoc_right _ (by assumption)
  solve_by_elim [comm]

@[simp]
theorem rotate_right :
  Γ ≡ Γ0 ⋈ Γ1 →
  Γ0 ≡ Γ2 ⋈ Γ3 →
  ∃ Γ4, Γ ≡ Γ4 ⋈ Γ3 ∧ Γ4 ≡ Γ1 ⋈ Γ2
:= by
  intros
  apply assoc_left _ (by assumption)
  solve_by_elim [comm]
end Split

@[expose, simp]
def Le (m : Mode) (Γ : AContext (Mode := Mode)) : Prop :=
  ∀ ⦃n r S⦄, ⟨n, r, S⟩ ∈ Γ → m ≤ n ∨ r = .ue

@[expose]
notation:36 m:36 " ⊑ " Γ:36 => Le m Γ

@[expose]
notation:36 Γ:36 " ⊒ " m:36 => Le m Γ

namespace Le
variable {m n : Mode}

@[simp]
theorem nil : [] ⊒ m := by simp_all

@[simp]
theorem cons : n ≥ m ∨ r = .ue → Γ ⊒ m → ⟨n, r, S⟩ :: Γ ⊒ m := by
  intros _ _ _ _ _ ih
  simp_all only [Le, List.mem_cons]
  cases ih <;> (subst_eqs; solve_by_elim)

theorem cons_invert :
  ⟨n, r, S⟩ :: Γ ⊒ m →
  (n ≥ m ∨ r = .ue) ∧ Γ ⊒ m
:= by
  intros
  simp_all only [Le, List.mem_cons]
  and_intros <;> intros
  · solve_by_elim
  · apply_assumption
    · right; assumption

theorem cons2_invert :
  ⟨n1, r1, S1⟩ :: ⟨n0, r0, S0⟩ :: Γ ⊒ m →
  (n1 ≥ m ∨ r1 = .ue) ∧ (n0 ≥ m ∨ r0 = .ue) ∧ Γ ⊒ m
:= by
  intros
  apply And.imp (fun h ↦ h) ?_ (by apply cons_invert <;> assumption)
  apply cons_invert

theorem induct
    (m : Mode)
    (motive : ∀ Γ, Γ ⊒ m → Prop)
    (nil : motive [] (by apply nil))
    (cons : ∀ {n r S Γ},
      (hge : n ≥ m ∨ r = .ue) →
      (hGe : Γ ⊒ m) →
      motive Γ hGe →
      motive (⟨n, r, S⟩ :: Γ) (by solve_by_elim [cons]))
    (Γ : AContext)
    (hGe : Γ ⊒ m) :
  motive Γ hGe
:= by
  induction Γ <;> try solve_by_elim
  next head _ _ =>
    replace ⟨hGe , _⟩ := cons_invert hGe
    have ⟨_, _, _⟩ := head
    solve_by_elim [cons]

@[simp]
theorem trans : Γ ⊒ m → m ≥ n → Γ ⊒ n := by
  intros hGe _
  have : ∀ l, l ≥ m → l ≥ n := by intros; trans <;> assumption
  induction Γ, hGe using induct m with
  | nil      => simp
  | cons hge =>
    apply cons ?_ (by solve_by_elim)
    cases hge <;>
      first
      | left; solve_by_elim
      | right; solve_by_elim
end Le

@[simp]
theorem Admit_Wk_Le_implies_Flex :
  admits .Wk m → Γ ⊒ m → Flex (Mode := Mode) Γ
:= by
  intros hWk hGe
  induction Γ, hGe using Le.induct m <;> try solve_by_elim
  next hge _ _ =>
    constructor <;> try solve_by_elim
    apply Or.imp ?_ ?_ hge <;> intros
    · apply admits_mono <;> assumption
    · simp_all

@[simp]
theorem Split_Flex_implies_Flex :
  Γ ≡ Γ0 ⋈ Γ1 → Flex Γ0 → Flex Γ1 → Flex (Mode := Mode) Γ
:= by
  intros hSpl h0 h1
  induction hSpl <;> try solve_by_elim
  next hSplHead _ _ =>
    rcases h0
    rcases h1
    apply Usage.Split.eq_elim hSplHead <;>
      (intro; subst_eqs; solve_by_elim)

variable {m : Mode} in
@[simp]
theorem Split_Le_implies_Le :
  Γ ≡ Γ0 ⋈ Γ1 → Γ0 ⊒ m → Γ1 ⊒ m → Γ ⊒ m
:= by
  intros hSpl h0 h1
  induction hSpl <;> try solve_by_elim
  next hSplHead _ _ =>
    have ⟨_, _⟩ := AContext.Le.cons_invert h0
    have ⟨_, _⟩ := AContext.Le.cons_invert h1
    apply AContext.Le.cons _ (by solve_by_elim)
    apply Usage.Split.eq_elim hSplHead <;>
      (intro; subst_eqs; assumption)
end AContext
end
