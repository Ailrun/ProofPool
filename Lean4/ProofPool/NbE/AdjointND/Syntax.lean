import Mathlib.Order.Defs.PartialOrder

import ProofPool.NbE.AdjointND.Common
import ProofPool.NbE.AdjointND.Modes

variable {Mode : Type u} [ModeSpec Mode]

inductive AType where
-- Inter-mode types
| up     (n m : Mode) (S : AType)
| tensor (n m : Mode) (S0 S1 : AType)
-- Intra-mode types
| arrow  (n m : Mode) (S T : AType)
| one      (m : Mode)
| top      (m : Mode)
| nat      (m : Mode)

inductive ATerm where
-- Variables
| var         (m : Mode) (x : ℕ)
-- up terms
| susp      (n m : Mode) (M : ATerm)
| force     (n m : Mode) (M : ATerm)
-- tensor terms
| pair      (n m : Mode) (M0 M1 : ATerm)
| letpair (l n m : Mode) (M N : ATerm)
-- arr terms
| lam       (n m : Mode) (S : AType (Mode := Mode)) (M : ATerm)
| app       (n m : Mode) (M N : ATerm)
-- one terms
| one         (m : Mode)
| letone    (n m : Mode) (M N : ATerm)
-- top terms
| top         (m : Mode)
-- nat terms
| zero        (m : Mode)
| succ        (m : Mode) (M : ATerm)
| natrec    (n m : Mode) (M : ATerm) (NZ NS : ATerm)

@[grind]
inductive Usage where
| ue | uz | uo

namespace Usage
open ModeSpec

@[grind]
inductive Split : Mode → TernaryRel Usage where
| ue_r  : Split m r  ue r
| uz_ue : Split m uz uz ue
| uz_uz : Split m uz uz uz
| uz_uo : Split m uo uz uo
| uo_ue : Split m uo uo ue
| uo_uz : Split m uo uo uz
| uo_uo : admits .Wk m → Split m uo uo uo

@[expose]
notation:36 r:36 " ≡ " r0:36 " ⋈⟨ " m " ⟩ " r1:36 => Split m r r0 r1

namespace Split
variable {m : Mode}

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

@[simp]
theorem eq_elim : ∀ {P : Usage → Prop},
  r ≡ r0 ⋈⟨ m ⟩ r1 →
  (r = r0 → P r) →
  (r = r1 → P r) →
  P r
:= by
  intros _ hSpl heq0 heq1
  rcases hSpl <;> simp_all
end Split
end Usage

abbrev Context := List (Mode × Usage × AType (Mode := Mode))

namespace Context
open ModeSpec

@[grind]
inductive Split : TernaryRel (Context (Mode := Mode)) where
| nil  : Split [] [] []
| cons : r ≡ r0 ⋈⟨ m ⟩ r1 →
         Split Γ Γ0 Γ1 →
         -------------------------------------------------------------
         Split (⟨m, r, S⟩ :: Γ) (⟨m, r0, S⟩ :: Γ0) (⟨m, r1, S⟩ :: Γ1)

@[expose]
notation:36 Γ:36 " ≡ " Γ0:36 " ⋈ " Γ1:36 => Split Γ Γ0 Γ1

namespace Split
variable {Γ Γ0 Γ1 Γ2 Γ3 : Context (Mode := Mode)}

omit Γ2 Γ3 in
@[simp]
theorem comm :
  Γ ≡ Γ0 ⋈ Γ1 →
  Γ ≡ Γ1 ⋈ Γ0
:= by
  intros hSpl
  induction hSpl <;> grind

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
  apply assoc_right ?left ?right
  case right => assumption
  case left  => solve_by_elim [comm]

@[simp]
theorem rotate_right :
  Γ ≡ Γ0 ⋈ Γ1 →
  Γ0 ≡ Γ2 ⋈ Γ3 →
  ∃ Γ4, Γ ≡ Γ4 ⋈ Γ3 ∧ Γ4 ≡ Γ1 ⋈ Γ2
:= by
  intros
  apply assoc_left ?left ?right
  case right => assumption
  case left  => apply_rules [comm]
end Split

@[grind]
inductive Le : Mode → Context (Mode := Mode) → Prop where
| nil  : Le m []
| cons : m ≤ n ∨ r = .ue → Le m Γ → Le m (⟨n, r, S⟩ :: Γ)

@[expose]
notation:36 m:36 " ⊑ " Γ:36 => Le m Γ

@[expose]
notation:36 Γ:36 " ⊒ " m:36 => Le m Γ

namespace Le
variable {m n : Mode}

@[simp]
theorem trans : Γ ⊒ m → m ≥ n → Γ ⊒ n := by
  intros hGe hge
  induction hGe <;> constructor <;> try solve_by_elim
  next hHead _ ih =>
    rcases hHead
    · left; trans <;> assumption
    · simp_all
end Le
end Context

namespace AType
inductive WF : Mode → AType → Prop where
| up     : m ≥ n → WF n S →
           WF m (up n m S)
| tensor : n ≥ m → WF n S0 → WF m S1 →
           WF m (tensor n m S0 S1)
| arrow  : n ≥ m → WF n S → WF m T →
           WF m (arrow n m S T)
| one    : WF m (one m)
| top    : WF m (top m)
| nat    : WF m (nat m)
end AType

namespace Context
inductive WF : Context (Mode := Mode) → Prop where
| nil  : WF []
| cons : (r ≠ .ue → AType.WF m S) →
         WF Γ →
         WF (⟨m, r, S⟩ :: Γ)
end Context

notation:36 "⊢⟨ " m " ⟩ " ty " wf" => AType.WF m ty
notation:36 "⊢ " ctx " cwf" => Context.WF ctx

namespace Context
variable {Γ Γ0 Γ1 : Context (Mode := Mode)}

@[simp]
theorem Split_WF_implies_WF :
  Γ ≡ Γ0 ⋈ Γ1 → ⊢ Γ0 cwf → ⊢ Γ1 cwf → ⊢ Γ cwf
:= by
  intros hSpl h0 h1
  induction hSpl
  case nil                                         => simp_all
  case cons m r r0 r1 Γ _ _ S hSplHead hSplTail ih =>
    rcases h0 with ⟨⟩ | ⟨hSplTail0, hCWf0⟩
    rcases h1 with ⟨⟩ | ⟨hSplTail1, hCWf1⟩
    apply Usage.Split.eq_elim (Mode := Mode) hSplHead <;>
      (intro; subst_eqs; constructor) <;> solve_by_elim

@[simp]
theorem Split_Le_implies_Le :
  Γ ≡ Γ0 ⋈ Γ1 → Γ0 ⊒ m → Γ1 ⊒ m → Γ ⊒ m
:= by
  intros hSpl h0 h1
  induction hSpl
  case nil                                          => simp_all
  case cons m' r r0 r1 Γ _ _ S hSplHead hSplTail ih =>
    rcases h0 with ⟨⟩ | ⟨hSplTail0, hm0⟩
    rcases h1 with ⟨⟩ | ⟨hSplTail1, hm1⟩
    apply Usage.Split.eq_elim (Mode := Mode) hSplHead <;>
      (intro; subst_eqs; solve_by_elim)

omit Γ0 Γ1 in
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
end Context

set_option relaxedAutoImplicit true

namespace ATerm
def subst (M : ATerm (Mode := Mode)) (x : ℕ) (N : ATerm (Mode := Mode)) :
  ATerm (Mode := Mode)
:= by sorry

notation "⟦ " M " // " x " ⟧ " N => subst M x N

inductive WT : Context (Mode := Mode) → Mode → ATerm → AType → Prop where
| var     : Context.WF Γ → Γ ⊒ m →
            (h : x < Γ.length) →
            Γ[x] = (m, (.uo, S)) →
            WT Γ m (var m x) S
| susp    : m ≥ n → Γ ⊒ m →
            WT Γ n M S →
            WT Γ m (susp n m M) (.up n m S)
| force   : WT Γ m M (.up n m S) →
            WT Γ n (force n m M) S
| pair    : n ≥ m → Γ ≡ Γ0 ⋈ Γ1 →
            WT Γ0 n M0 S0 →
            WT Γ1 m M1 S1 →
            WT Γ m (pair n m M0 M1) (.tensor n m S0 S1)
| letpair : Γ ≡ Γ0 ⋈ Γ1 →
            WT Γ0 n M (.tensor l n S0 S1) →
            WT (⟨n, .uo, S1⟩ :: ⟨l, .uo, S0⟩ :: Γ1) m N T →
            WT Γ m (letpair l n m M N) T
| lam     : WT (⟨n, .uo, S⟩ :: Γ) m M T →
            WT Γ m (lam n m S M) (.arrow n m S T)
| app     : Γ ≡ Γ0 ⋈ Γ1 →
            WT Γ0 m M (.arrow n m S T) →
            WT Γ1 n N S →
            WT Γ m (app n m M N) T
| one     : Context.WF Γ → Γ ⊒ m →
            WT Γ m (one m) (.one m)
| letone  : n ≥ m → Γ ≡ Γ0 ⋈ Γ1 →
            WT Γ0 n M (.one n) →
            WT Γ1 m N S →
            WT Γ m (letone n m M N) S
| top     : Context.WF Γ → Γ ⊒ m →
            WT Γ m (top m) (.top m)
| zero    : Context.WF Γ → Γ ⊒ m →
            WT Γ m (zero m) (.nat m)
| succ    : WT Γ m M (.nat m) →
            WT Γ m (succ m M) (.nat m)
| natrec  : Γ ≡ Γ0 ⋈ Γ1 →
            WT Γ0 n M (.nat n) →
            WT Γ1 m NZ S →
            WT (⟨m, .uo, S⟩ :: ⟨n, .uo, .nat n⟩ :: Γ1) m NS S →
            WT Γ m (natrec n m M NZ NS) S

notation:37 Γ:37 " ⊢⟨ " m:37 " ⟩ " tm:37 " ∷ " ty:37 => WT Γ m tm ty

namespace WT
syntax "WT_presup_done" : tactic
macro_rules
  | `(tactic|WT_presup_done) =>
  `(tactic|
    and_intros <;>
      first
      | apply_rules [Context.Split_WF_implies_WF]
      | apply Context.Split_Le_implies_Le <;>
          solve_by_elim [Context.Le.trans]
      | solve_by_elim [Context.Le.trans]
      | constructor <;> simp_all
      | skip)

theorem presup : ∀ {m : Mode} {Γ M T},
  Γ ⊢⟨ m ⟩ M ∷ T →
  ⊢ Γ cwf ∧ Γ ⊒ m ∧ ⊢⟨ m ⟩ T wf
:= by
  intros _ _ _ _ hWt
  induction hWt using rec
  case' var                   => simp_all only [true_and]
                                 solve_by_elim [Context.WF_getElem_implies_WF]
  case' susp    ihM           => have ⟨_, _, _⟩ := ihM
  case' force   ihM           => have ⟨_, _, hWF⟩ := ihM
                                 rcases hWF
  case' pair    ihM0 ihM1     => have ⟨_, _, _⟩ := ihM0
                                 have ⟨_, _, _⟩ := ihM1
  case' letpair ihM ihN       => have ⟨_, _, _⟩ := ihM
                                 have ⟨hWF, hGe, _⟩ := ihN
                                 rcases hWF with _ | ⟨_, _ | ⟨⟩⟩
                                 rcases hGe with _ | ⟨⟨⟩, _ | ⟨⟨⟩, _⟩⟩ <;> try contradiction
  case' lam     ihM           => have ⟨hWF, hGe, _⟩ := ihM
                                 rcases hWF
                                 rcases hGe
  case' app     ihM ihN       => have ⟨_, _, hWF⟩ := ihM
                                 have ⟨_, _, _⟩ := ihN
                                 rcases hWF
  case' one                   => simp_all [AType.WF.one]
  case' letone  ihM ihN       => have ⟨_, _, _⟩ := ihM
                                 have ⟨_, _, _⟩ := ihN
  case' top                   => simp_all [AType.WF.top]
  case' zero                  => simp_all [AType.WF.nat]
  case' succ    ihM           => simp_all
  case' natrec  ihM ihNZ ihNS => have ⟨_, _, _⟩ := ihM
                                 have ⟨_, _, _⟩ := ihNZ
                                 have ⟨_, hGe, _⟩ := ihNS
                                 rcases hGe with _ | ⟨⟨⟩, _ | ⟨⟨⟩, _⟩⟩ <;> try contradiction
  all_goals WT_presup_done
end WT

inductive EQ : Context (Mode := Mode) → Mode → ATerm → ATerm → AType → Prop where
-- Variable rules
| var         : Context.WF Γ → Γ ⊒ m →
                (h : x < Γ.length) →
                Γ[x] = (m, (.uo, S)) →
                EQ Γ m (var m x) (var m x) S
-- .up rules
| susp        : m ≥ n → Γ ⊒ m →
                Γ ⊢⟨ n ⟩ M ∷ S →
                EQ Γ m (susp n m M) (susp n m M) (.up n m S)
| force       : EQ Γ m M M' (.up n m S) →
                EQ Γ n (force n m M) (force n m M') S
| up_beta     : Γ ⊢⟨ n ⟩ M ∷ S →
                EQ Γ n (force n m (susp n m M)) M S
-- is eta rule reasonable?
| up_eta      : Γ ⊢⟨ m ⟩ M ∷ .up n m S →
                EQ Γ m (susp n m (force n m M)) M (.up n m S)
-- .tensor rules
| pair        : n ≥ m → Γ ≡ Γ0 ⋈ Γ1 →
                EQ Γ0 n M0 M0' S0 →
                EQ Γ1 m M1 M1' S1 →
                EQ Γ m (pair n m M0 M1) (pair n m M0' M1') (.tensor n m S0 S1)
| letpair     : Γ ≡ Γ0 ⋈ Γ1 →
                EQ Γ0 n M M' (.tensor l n S0 S1) →
                EQ (⟨n, .uo, S1⟩ :: ⟨l, .uo, S0⟩ :: Γ1) m N N' T →
                EQ Γ m (letpair l n m M N) (letpair l n m M' N') T
| tensor_beta : Γ ≡ Γ0 ⋈ Γ1 → Γ0 ≡ Γ00 ⋈ Γ01 →
                Γ00 ⊢⟨ l ⟩ M0 ∷ S0 →
                Γ01 ⊢⟨ n ⟩ M1 ∷ S1 →
                ⟨n, .uo, S1⟩ :: ⟨l, .uo, S0⟩ :: Γ1 ⊢⟨ m ⟩ N ∷ T →
                EQ Γ m (letpair l n m (pair l n M0 M1) N) (⟦ M0 // 0 ⟧ ⟦ M1 // 0 ⟧ N) T
-- .arrow rules
| lam         : EQ (⟨n, .uo, S⟩ :: Γ) m M M' T →
                EQ Γ m (lam n m S M) (lam n m S M') (.arrow n m S T)
| app         : Γ ≡ Γ0 ⋈ Γ1 →
                EQ Γ0 m M M' (.arrow n m S T) →
                EQ Γ1 n N N' S →
                EQ Γ m (app n m M N) (app n m M' N') T
| arrow_beta  : Γ ≡ Γ0 ⋈ Γ1 →
                ⟨n, .uo, S⟩ :: Γ0 ⊢⟨ m ⟩ M ∷ T →
                Γ1 ⊢⟨ n ⟩ N ∷ S →
                EQ Γ m (app n m (lam n m S M) N) (⟦ N // 0 ⟧ M) T
-- .one rules
| one         : Context.WF Γ → Γ ⊒ m →
                EQ Γ m (one m) (one m) (.one m)
| letone      : n ≥ m → Γ ≡ Γ0 ⋈ Γ1 →
                EQ Γ0 n M M' (.one n) →
                EQ Γ1 m N N' S →
                EQ Γ m (letone n m M N) (letone n m M' N') S
| one_beta    : n ≥ m → Γ ⊢⟨ m ⟩ N ∷ S →
                EQ Γ m (letone n m (.one n) N) N S
-- .top rules
| top         : Context.WF Γ → Γ ⊒ m →
                EQ Γ m (top m) (top m) (.top m)
| top_eta     : Γ ⊢⟨ m ⟩ M ∷ .top m →
                EQ Γ m M (top m) (.top m)
-- .nat rules
| zero        : Context.WF Γ → Γ ⊒ m →
                EQ Γ m (zero m) (zero m) (.nat m)
| succ        : EQ Γ m M M' (.nat m) →
                EQ Γ m (succ m M) (succ m M') (.nat m)
| natrec      : Γ ≡ Γ0 ⋈ Γ1 →
                EQ Γ0 n M M' (.nat n) →
                EQ Γ1 m NZ NZ' S →
                EQ (⟨m, .uo, S⟩ :: ⟨n, .uo, .nat n⟩ :: Γ1) m NS NS' S →
                EQ Γ m (natrec n m M NZ NS) (natrec n m M' NZ' NS') S
-- TODO: Add reduction rules for .nat
end ATerm
