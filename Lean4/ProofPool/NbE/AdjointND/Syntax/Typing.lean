module
import MutualInduction
import Joint

public import ProofPool.NbE.AdjointND.Syntax.Operations

/-! Typing rules and properties -/
public section

variable {Mode : Type u} [ModeSpec Mode]

------------------------------------------------------------
/-! ## Well-formedness of types -/
------------------------------------------------------------
namespace AType
inductive WF : Mode → UnaryRel (AType _) where
| up      : m ≥ n → WF n S →
            WF m (up n m S)
| tensor  : n ≥ m → WF n S0 → WF m S1 →
            WF m (tensor n m S0 S1)
| arrow   : n ≥ m → WF n S → WF m T →
            WF m (arrow n m S T)
| product : WF m S0 → WF m S1 →
            WF m (product m S0 S1)
| one     : WF m (one m)
| top     : WF m (top m)
| nat     : WF m (nat m)

notation:36 "⊢⟨ " m " ⟩ " S " wf" => WF m S

/--
A helper definition to check type well-formedness modulo availability.
-/
@[simp]
abbrev WF' (m : Mode) (r : Usage) (S : AType Mode) : Prop :=
  r = .uo → ⊢⟨ m ⟩ S wf

notation:36 "⊢⟨ " m " // " r " ⟩ " S " wf" => WF' m r S

theorem WF.down {n m : Mode} : n ≥ m → ⊢⟨ n ⟩ S wf → ⊢⟨ m ⟩ down n m S wf := by
  intros
  solve_by_elim

theorem WF.down.invert {n m : Mode} : ⊢⟨ m ⟩ AType.down n m S wf → n ≥ m ∧ ⊢⟨ n ⟩ S wf := by
  rintro ⟨⟩
  solve_by_elim

@[simp]
theorem WF'.ue {m : Mode} : ⊢⟨ m // .ue ⟩ S wf := by intro; contradiction
end AType

------------------------------------------------------------
/-! ## Well-formedness of contexts -/
------------------------------------------------------------
namespace AContext
inductive WF : UnaryRel (AContext Mode) where
| nil  : WF []
| cons : ⊢⟨ m // r ⟩ S wf →
         WF Γ →
         WF (⟨m, r, S⟩ :: Γ)

notation:36 "⊢ " Γ " cwf" => AContext.WF Γ

variable {Γ Γ0 Γ1 : AContext Mode}

@[simp]
theorem WF.collapse : ⊢ Γ.collapse cwf := by
  induction Γ
  · solve_by_elim
  · constructor <;> simp_all

@[simp]
theorem Split_WF_implies_WF :
  Γ ≡ Γ0 ⋈ Γ1 → ⊢ Γ0 cwf → ⊢ Γ1 cwf → ⊢ Γ cwf
:= by
  intros hSpl h0 h1
  induction hSpl
  case nil               => simp_all
  case cons hSplHead _ _ =>
    rcases h0 with ⟨⟩ | ⟨hSplTail0, hCWf0⟩
    rcases h1 with ⟨⟩ | ⟨hSplTail1, hCWf1⟩
    apply Usage.Split.eq_elim hSplHead <;>
      (intro; subst_eqs; solve_by_elim)

@[simp]
theorem WF_getElem_implies_WF :
  (h : x < Γ.length) →
  Γ[x] = (m, (.uo, S)) →
  ⊢ Γ cwf →
  ⊢⟨ m ⟩ S wf
:= by
  intros
  induction x generalizing Γ <;> rcases Γ <;> try contradiction
  case zero hWF => rcases hWF; simp_all
  case succ hWF => rcases hWF; solve_by_elim

@[simp]
theorem WF_getElem_implies_WF' :
  (h : x < Γ.length) →
  Γ[x] = (m, (r, S)) →
  ⊢ Γ cwf →
  ⊢⟨ m // r ⟩ S wf
:= by
  intros
  induction x generalizing Γ <;> rcases Γ <;> try contradiction
  case zero hWF => rcases hWF; simp_all
  case succ hWF => rcases hWF; solve_by_elim
end AContext

set_option relaxedAutoImplicit true

------------------------------------------------------------
/-! ## Typing of terms and substitutions -/
------------------------------------------------------------
mutual
  open ATerm ASubst

  inductive ATerm.WT : AContext _ → Mode → AType _ → UnaryRel (ATerm _) where
  | var      : ⊢ Γ cwf → Γ ⊒ m →
               (h : x < Γ.length) →
               Γ[x] = (m, (.uo, S)) →
               ATerm.WT Γ m S (var m x)
  | susp     : m ≥ n → Γ ⊒ m →
               ATerm.WT Γ n S M →
               ATerm.WT Γ m (.up n m S) (susp n m M)
  | force    : ATerm.WT Γ m (.up n m S) M →
               ATerm.WT Γ n S (force n m M)
  | tuple    : n ≥ m → Γ ≡ Γ0 ⋈ Γ1 →
               ATerm.WT Γ0 n S0 M0 →
               ATerm.WT Γ1 m S1 M1 →
               ATerm.WT Γ m (.tensor n m S0 S1) (tuple n m M0 M1)
  | lettuple : Γ ≡ Γ0 ⋈ Γ1 →
               ATerm.WT Γ0 n (.tensor l n S0 S1) M →
               ATerm.WT (⟨n, .uo, S1⟩ :: ⟨l, .uo, S0⟩ :: Γ1) m T N →
               ATerm.WT Γ m T (lettuple l n m M N T)
  | lam      : ATerm.WT (⟨n, .uo, S⟩ :: Γ) m T M →
               ATerm.WT Γ m (.arrow n m S T) (lam n m S M)
  | app      : Γ ≡ Γ0 ⋈ Γ1 →
               ATerm.WT Γ0 m (.arrow n m S T) M →
               ATerm.WT Γ1 n S N →
               ATerm.WT Γ m T (app n m M N)
  | one      : ⊢ Γ cwf → Γ ⊒ m →
               ATerm.WT Γ m (.one m) (one m)
  | letone   : n ≥ m → Γ ≡ Γ0 ⋈ Γ1 →
               ATerm.WT Γ0 n (.one n) M →
               ATerm.WT Γ1 m S N →
               ATerm.WT Γ m S (letone n m M N S)
  | top      : ⊢ Γ cwf → Γ ⊒ m →
               ATerm.WT Γ m (.top m) (top m)
  | zero     : ⊢ Γ cwf → Γ ⊒ m →
               ATerm.WT Γ m (.nat m) (zero m)
  | succ     : ATerm.WT Γ m (.nat m) M →
               ATerm.WT Γ m (.nat m) (succ m M)
  | natrec   : Γ ≡ Γ0 ⋈ Γ1 →
               ATerm.WT Γ0 n (.nat n) M →
               ATerm.WT Γ1 m S NZ →
               ATerm.WT (⟨m, .uo, S⟩ :: ⟨n, .uo, .nat n⟩ :: Γ1) m S NS →
               ATerm.WT Γ m S (natrec n m M NZ NS S)
  | subst    : Γ ⊒ m →
               ASubst.WT Γ Δ σ →
               ATerm.WT Δ m S M →
               ATerm.WT Γ m S (⟦ σ ⟧ M)

  inductive ASubst.WT : AContext _ → AContext _ → UnaryRel (ASubst _) where
  | id      : ⊢ Γ cwf →
              ASubst.WT Γ Γ id
  | weaken  : ⊢ Γ cwf →
              ⊢⟨ m // r ⟩ S wf →
              ASubst.WT (⟨m, r, S⟩ :: Γ) Γ weaken
  | extend  : Γ ≡ Γ0 ⋈ Γ1 →
              ⊢ Γ0 cwf →
              (r = .uo → ATerm.WT Γ0 m S M) →
              ASubst.WT Γ1 Δ σ →
              ASubst.WT Γ (⟨m, r, S⟩ :: Δ) (extend M σ)
  | compose : ASubst.WT Δ Ψ σ →
              ASubst.WT Γ Δ τ →
              ASubst.WT Γ Ψ (compose σ τ)
end

notation:37 Γ:37 " ⊢⟨ " m:37 " ⟩ " M:37 " ∷ " S:37 => ATerm.WT Γ m S M
notation:37 Γ:37 " ⊢s " σ:37 " ∷ " Δ:37 => ASubst.WT Γ Δ σ

-- We cannot use `ModeSpec Mode` here as MutualInduction library does
-- not support instances properly. Thus, we define these mutual
-- inductive theorems as proof details and provide a separate, "real"
-- theorems the proof.
open AContext in
joint {Mode' : Type u} (_ : ModeSpec Mode') {Γ : AContext Mode'}
  private theorem ATerm.WT.presup_joint {m M T} :
    (hWT : Γ ⊢⟨ m ⟩ M ∷ T) →
    ⊢ Γ cwf ∧ Γ ⊒ m ∧ ⊢⟨ m ⟩ T wf
  private theorem ASubst.WT.presup_joint {σ Δ} :
    (hWT : Γ ⊢s σ ∷ Δ) →
    ⊢ Γ cwf ∧ ⊢ Δ cwf
by
  all_goals intros hWT
  mutual_induction hWT, hWT
  case var => simp_all only [true_and]
              solve_by_elim [WF_getElem_implies_WF]
  all_goals
    repeat'
      first
      | rename _ = Usage.uo → _ ∧ _ => himpand
        have : (_ = Usage.uo → _) ∧ (_ = Usage.uo → _) := imp_and.mp himpand
        clear himpand
      | rename _ ∧ _ => hand
        rcases hand
      | rename Usage.uo = Usage.uo → _ => himp
        replace himp := himp (refl _)
      | rename (_ :: _ :: _ ⊒ _) => hGe
        replace hGe := Le.cons2_invert hGe
        rcases hGe
      | rename (_ :: _ ⊒ _) => hGe
        replace hGe := Le.cons_invert hGe
        rcases hGe
      | rename (⊢ _ :: _ cwf) => hWF
        rcases hWF
      | rename (⊢⟨ _ ⟩ _ wf) => hWF
        rcases hWF
        fail_if_success (on_goal 2 => skip)
    and_intros <;>
      first
      | solve_by_elim [Split_WF_implies_WF]
      | apply Split_Le_implies_Le <;>
          solve_by_elim [Le.trans]
      | solve_by_elim [Le.trans]

variable {Γ : AContext Mode}

theorem ATerm.WT.presup :
  Γ ⊢⟨ m ⟩ M ∷ T →
  ⊢ Γ cwf ∧ Γ ⊒ m ∧ ⊢⟨ m ⟩ T wf
:= ATerm.WT.presup_joint _

theorem ASubst.WT.presup :
  Γ ⊢s σ ∷ Δ →
  ⊢ Γ cwf ∧ ⊢ Δ cwf
:= ASubst.WT.presup_joint _

namespace ATerm.WT
open AContext

theorem down {n m : Mode} : n ≥ m → Γ ⊢⟨ n ⟩ M ∷ S → Γ ⊢⟨ m ⟩ down n m M ∷ .down n m S := by
  intros
  constructor <;> 
    solve_by_elim [Split.id_right, WF.collapse, Le.collapse, AType.WF'.ue]

theorem letdown {l n m : Mode} :
  n ≥ m →
  Γ ≡ Γ0 ⋈ Γ1 →
  Γ0 ⊢⟨ n ⟩ M ∷ .down l n S →
  ⟨l, .uo, S⟩ :: Γ1 ⊢⟨ m ⟩ N ∷ T →
  Γ ⊢⟨ m ⟩ letdown l n m M N T ∷ T
:= by
  intros
  rename (_ :: _ ⊢⟨ _ ⟩ _ ∷ _) => hWT
  obtain ⟨_, _, _⟩ := hWT.presup
  constructor; on_goal 1 2 => solve_by_elim
  constructor <;> solve_by_elim [Le.cons]
end ATerm.WT
end
