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
inductive WF : Mode → AType _ → Prop where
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
  ⊢⟨ m ⟩ S wf ∨ r = .ue

notation:36 "⊢⟨ " m " // " r " ⟩ " S " wf" => WF' m r S

theorem WF.down {n m : Mode} : n ≥ m → ⊢⟨ n ⟩ S wf → ⊢⟨ m ⟩ down n m S wf := by
  intros
  solve_by_elim

theorem WF.down.invert {n m : Mode} : ⊢⟨ m ⟩ AType.down n m S wf → n ≥ m ∧ ⊢⟨ n ⟩ S wf := by
  rintro ⟨⟩
  solve_by_elim

@[simp]
theorem WF'.ue {m : Mode} : ⊢⟨ m // .ue ⟩ S wf := by right; rfl
end AType

------------------------------------------------------------
/-! ## Well-formedness of contexts -/
------------------------------------------------------------
namespace AContext
inductive WF : AContext Mode → Prop where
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

  inductive ATerm.WT : AContext _ → Mode → ATerm _ → AType _ → Prop where
  | var      : ⊢ Γ cwf → Γ ⊒ m →
               (h : x < Γ.length) →
               Γ[x] = (m, (.uo, S)) →
               ATerm.WT Γ m (var m x) S
  | susp     : m ≥ n → Γ ⊒ m →
               ATerm.WT Γ n M S →
               ATerm.WT Γ m (susp n m M) (.up n m S)
  | force    : ATerm.WT Γ m M (.up n m S) →
               ATerm.WT Γ n (force n m M) S
  | tuple    : n ≥ m → Γ ≡ Γ0 ⋈ Γ1 →
               ATerm.WT Γ0 n M0 S0 →
               ATerm.WT Γ1 m M1 S1 →
               ATerm.WT Γ m (tuple n m M0 M1) (.tensor n m S0 S1)
  | lettuple : Γ ≡ Γ0 ⋈ Γ1 →
               ATerm.WT Γ0 n M (.tensor l n S0 S1) →
               ATerm.WT (⟨n, .uo, S1⟩ :: ⟨l, .uo, S0⟩ :: Γ1) m N T →
               ATerm.WT Γ m (lettuple l n m M N T) T
  | lam      : ATerm.WT (⟨n, .uo, S⟩ :: Γ) m M T →
               ATerm.WT Γ m (lam n m S M) (.arrow n m S T)
  | app      : Γ ≡ Γ0 ⋈ Γ1 →
               ATerm.WT Γ0 m M (.arrow n m S T) →
               ATerm.WT Γ1 n N S →
               ATerm.WT Γ m (app n m M N) T
  | one      : ⊢ Γ cwf → Γ ⊒ m →
               ATerm.WT Γ m (one m) (.one m)
  | letone   : n ≥ m → Γ ≡ Γ0 ⋈ Γ1 →
               ATerm.WT Γ0 n M (.one n) →
               ATerm.WT Γ1 m N S →
               ATerm.WT Γ m (letone n m M N S) S
  | top      : ⊢ Γ cwf → Γ ⊒ m →
               ATerm.WT Γ m (top m) (.top m)
  | zero     : ⊢ Γ cwf → Γ ⊒ m →
               ATerm.WT Γ m (zero m) (.nat m)
  | succ     : ATerm.WT Γ m M (.nat m) →
               ATerm.WT Γ m (succ m M) (.nat m)
  | natrec   : Γ ≡ Γ0 ⋈ Γ1 →
               ATerm.WT Γ0 n M (.nat n) →
               ATerm.WT Γ1 m NZ S →
               ATerm.WT (⟨m, .uo, S⟩ :: ⟨n, .uo, .nat n⟩ :: Γ1) m NS S →
               ATerm.WT Γ m (natrec n m M NZ NS S) S
  | subst    : Γ ⊒ m →
               ASubst.WT Γ σ Δ →
               ATerm.WT Δ m M S →
               ATerm.WT Γ m (⟦ σ ⟧ M) S

  inductive ASubst.WT : AContext _ → ASubst _ → AContext _ → Prop where
  | id      : ⊢ Γ cwf →
              ASubst.WT Γ id Γ
  | weaken  : ⊢ Γ cwf →
              ⊢⟨ m // r ⟩ S wf →
              ASubst.WT (⟨m, r, S⟩ :: Γ) weaken Γ
  | extend  : Γ ≡ Γ0 ⋈ Γ1 →
              ATerm.WT Γ0 m M S →
              ASubst.WT Γ1 σ Δ →
              ASubst.WT Γ (extend M σ) (⟨m, r, S⟩ :: Δ)
  | compose : ASubst.WT Δ σ Ψ →
              ASubst.WT Γ τ Δ →
              ASubst.WT Γ (compose σ τ) Ψ
end

notation:37 Γ:37 " ⊢⟨ " m:37 " ⟩ " M:37 " ∷ " S:37 => ATerm.WT Γ m M S
notation:37 Γ:37 " ⊢s " σ:37 " ∷ " Δ:37 => ASubst.WT Γ σ Δ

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
      | rename _ ∧ _ => hand
        rcases hand
      | rename _ ∨ _ => hor
        rcases hor
        on_goal 2 => contradiction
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
