import Mathlib.Order.Defs.PartialOrder

import ProofPool.NbE.AdjointND.Modes

variable {Mode : Type u} [ModeSpec Mode]

inductive AType : Mode → Type (u + 1) where
-- Inter-mode types
| AUp     n m (S : AType n)               : AType m
| ATensor n m (S : AType n) (T : AType m) : AType m
-- Intra-mode types
| AArrow  n m (S : AType n) (T : AType m) : AType m
| AOne      m                             : AType m
| ATop      m                             : AType m
| ANat      m                             : AType m

inductive ATerm : Mode → Type (u + 1) where
-- Variables
| AVar                  m (x : ℕ)                                       : ATerm m
-- AUp terms
| ASusp               n m (M : ATerm n)                                 : ATerm m
| AForce              n m (M : ATerm m)                                 : ATerm n
-- ATensor terms
| APair               n m (M0 : ATerm n) (M1 : ATerm m)                 : ATerm m
| ALetPair (l n m : Mode) (M : ATerm n) (N : ATerm m)                   : ATerm m
-- AArr terms
| ALam       (n m : Mode) (S : AType n) (M : ATerm m)                   : ATerm m
| AApp                n m (M : ATerm m) (N : ATerm n)                   : ATerm m
-- AOne terms
| AOne                  m                                               : ATerm m
| ALetOne             n m (M : ATerm n) (N : ATerm m)                   : ATerm m
-- ATop terms
| ATop                  m                                               : ATerm m
-- ANat terms
| AZero                                                                 : ATerm m
| ASuc                    (M : ATerm m)                                 : ATerm m
| ARec                    (M : ATerm n) (S : AType m) (NZ NS : ATerm m) : ATerm m

@[grind]
inductive Usage where
| E | Z | O

@[grind]
inductive USplit : Mode → (_ _ _ : Usage) → Prop where
| Er : USplit m r E r
| ZE : USplit m Z Z E
| ZZ : USplit m Z Z Z
| ZO : USplit m O Z O
| OE : USplit m O O E
| OZ : USplit m O O Z
| OO : ModeSpec.admits .Wk m → USplit m O O O

abbrev Context := List (Σ (m : Mode), Usage × AType m)

@[grind]
inductive CSplit : (_ _ _ : Context (Mode := Mode)) → Prop where
| nil  : CSplit [] [] []
| cons : USplit m r r0 r1 → CSplit Γ Γ0 Γ1 →
         CSplit (⟨m, r, S⟩ :: Γ) (⟨m, r0, S⟩ :: Γ0) (⟨m, r1, S⟩ :: Γ1)

inductive CLe : Mode → Context (Mode := Mode) → Prop where
| nil  : CLe m []
| cons : m ≤ n ∨ r = E → CLe m Γ → CLe m (⟨n, r, S⟩ :: Γ)

mutual
inductive AWf : Context (Mode := Mode) → {m : Mode} → AType m → Prop where
| AUp     : m ≥ n → AWf Γ S →
            AWf Γ (.AUp n m S)
| ATensor : n ≥ m → CSplit Γ Γ0 Γ1 → CLe n Γ0 → AWf Γ0 S → AWf Γ1 T →
            AWf Γ (.ATensor n m S T)
| AArrow  : n ≥ m → CSplit Γ Γ0 Γ1 → CLe n Γ0 → AWf Γ0 S → AWf Γ1 T →
            AWf Γ (.AArrow n m S T)
| AOne    : ACWf Γ → CLe m Γ → AWf Γ (.AOne m)
| ATop    : ACWf Γ → CLe m Γ → AWf Γ (.ATop m)
| ANat    : ACWf Γ → CLe m Γ → AWf Γ (.ANat m)

inductive ACWf : Context (Mode := Mode) → Prop where
| nil  : ACWf []
| cons : CSplit Γ Γ0 Γ1 → CLe m Γ0 → (r ≠ E → AWf Γ0 S) → ACWf Γ → ACWf (⟨m, r, S⟩ :: Γ)
end

notation ctx " ⊢ " ty " wf" => AWf ctx ty
notation "⊢ " ctx " cwf" => ACWf ctx

@[simp, grind ., grind →]
theorem USplit_comm : ∀ {m : Mode} {r r0 r1},
  USplit m r r0 r1 → USplit m r r1 r0
:= by
  intros _ _ _ _ hSpl
  induction hSpl <;> grind

@[simp, grind .]
theorem USplit_assoc_left : ∀ {m : Mode} {r r0 r1 r2 r3},
  USplit m r r0 r1 → USplit m r1 r2 r3 → ∃ r0', USplit m r r0' r3
:= by
  intros _ _ _ _ _ _ hSpl0 hSpl1
  rcases hSpl0 <;> rcases hSpl1 <;> repeat' constructor

@[simp, grind .]
theorem USplit_assoc_right : ∀ {m : Mode} {r r0 r1 r2 r3},
  USplit m r r0 r1 → USplit m r0 r2 r3 → ∃ r1', USplit m r r2 r1'
:= by
  intros _ _ _ _ _ _ hSpl0 hSpl1
  rcases hSpl0 <;> rcases hSpl1 <;> repeat' constructor

@[simp, grind ., grind →]
theorem CSplit_comm : ∀ {Γ Γ0 Γ1 : Context (Mode := Mode)},
  CSplit Γ Γ0 Γ1 → CSplit Γ Γ1 Γ0
:= by
  intros _ _ _ hSpl
  induction hSpl <;> grind

@[simp, grind .]
theorem CSplit_assoc_left : ∀ {Γ Γ0 Γ1 Γ2 Γ3 : Context (Mode := Mode)},
  CSplit Γ Γ0 Γ1 → CSplit Γ1 Γ2 Γ3 → ∃ Γ0', CSplit Γ Γ0' Γ3
:= by
  intros _ _ _ Γ2 Γ3 hSpl0 hSpl1
  induction hSpl0 generalizing Γ2 Γ3
  case nil => cases hSpl1; constructor; constructor
  case cons hSplHead0 hSplTail0 ih0 =>
    rcases hSpl1 with _ | ⟨hSplHead1, hSplTail1⟩
    have ⟨_, _⟩ := USplit_assoc_left hSplHead0 hSplHead1
    have ⟨_, _⟩ := ih0 hSplTail1
    constructor
    constructor <;> apply_assumption

@[simp, grind .]
theorem CSplit_assoc_right : ∀ {Γ Γ0 Γ1 Γ2 Γ3 : Context (Mode := Mode)},
  CSplit Γ Γ0 Γ1 → CSplit Γ0 Γ2 Γ3 → ∃ Γ1', CSplit Γ Γ0 Γ1'
:= by
  intros _ _ _ Γ2 Γ3 hSpl0 hSpl1
  induction hSpl0 generalizing Γ2 Γ3
  case nil => cases hSpl1; constructor; constructor
  case cons hSplHead0 hSplTail0 ih0 =>
    rcases hSpl1 with _ | ⟨hSplHead1, hSplTail1⟩
    have ⟨_, _⟩ := USplit_assoc_right hSplHead0 hSplHead1
    have ⟨_, _⟩ := ih0 hSplTail1
    constructor
    constructor <;> apply_assumption

-- theorem CSplit_ACWf_implies_ACWf : ∀ {Γ Γ0 Γ1 : Context (Mode := Mode)},
--   CSplit Γ Γ0 Γ1 → ⊢ Γ0 cwf → ⊢ Γ1 cwf → ⊢ Γ cwf
-- := by
--   intros _ _ _ hSpl h0 h1
--   induction hSpl
--   case nil  => simp_all
--   case cons hSplHead hSplTail ih =>
--     rcases h0 with ⟨⟩ | ⟨hSplTail0, hm0, hWf0, hCWf0⟩
--     rcases h1 with ⟨⟩ | ⟨hSplTail1, hm1, hWf1, hCWf1⟩
--     constructor
--     · sorry
--     · sorry
--     · sorry

-- theorem presup_AWf : ∀ {m : Mode} {T : AType m}, Γ ⊢ T wf → ⊢ Γ cwf ∧ CLe m Γ := by
--   intros _ _ hWf
--   induction hWf using AWf.rec
--   case AUp hmn hWfS ihS => sorry
--   case ATensor hnm hSpl hn0 hWfS hWfT ihS ihT => sorry
--   case AArrow hnm hSpl hn0 hWfS hWfT ihS ihT => sorry
--   case AOne hCWf hm => simp_all
--   case ATop hCWf hm => simp_all
--   case ANat hCWf hm => simp_all
