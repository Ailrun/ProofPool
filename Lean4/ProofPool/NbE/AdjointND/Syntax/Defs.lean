module
public import ProofPool.NbE.AdjointND.Usage

/-! Definition of syntactic objects -/
public section

section
variable (Mode : Type u)

inductive AType where
-- Inter-mode types
| up      (n m : Mode) (S : AType)
| tensor  (n m : Mode) (S0 S1 : AType)
| arrow   (n m : Mode) (S T : AType)
-- Intra-mode types
| product   (m : Mode) (S T : AType)
| one       (m : Mode)
| top       (m : Mode)
| nat       (m : Mode)

@[expose, reducible, simp]
def AContext := List (Mode × Usage × AType Mode)

mutual
  inductive ATerm where
  -- Variables
  | var          (m : Mode) (x : ℕ)
  -- up terms
  | susp       (n m : Mode) (M : ATerm)
  | force      (n m : Mode) (M : ATerm)
  -- tensor terms
  | tuple      (n m : Mode) (M0 M1 : ATerm)
  | lettuple (l n m : Mode) (M N : ATerm) (T : AType Mode)
  -- arr terms
  | lam        (n m : Mode) (S : AType Mode) (M : ATerm)
  | app        (n m : Mode) (M N : ATerm)
  -- product terms
  | pair         (m : Mode) (M0 M1 : ATerm)
  | fst          (m : Mode) (M : ATerm)
  | snd          (m : Mode) (M : ATerm)
  -- one terms
  | one          (m : Mode)
  | letone     (n m : Mode) (M N : ATerm) (S : AType Mode)
  -- top terms
  | top          (m : Mode)
  -- nat terms
  | zero         (m : Mode)
  | succ         (m : Mode) (M : ATerm)
  | natrec     (n m : Mode) (M : ATerm) (NZ NS : ATerm) (S : AType Mode)
  -- Explicit substitutions
  | subst                   (M : ATerm) (σ : ASubst)

  inductive ASubst where
  | id
  | weaken
  | extend  (M : ATerm) (σ : ASubst)
  | compose             (σ τ : ASubst)
end

notation "⟦ " σ " ⟧ " M => ATerm.subst M σ

mutual
  inductive ANormalForm where
  | susp    (n m : Mode) (M : ATerm Mode)
  | tuple   (n m : Mode) (W0 W1 : ANormalForm)
  | lam     (n m : Mode) (S : AType Mode) (W : ANormalForm)
  | pair      (m : Mode) (W0 W1 : ANormalForm)
  | one       (m : Mode)
  | top       (m : Mode)
  | zero      (m : Mode)
  | succ      (m : Mode) (W : ANormalForm)
  | neutral              (Z : ANeutralForm)

  inductive ANeutralForm where
  | var          (m : Mode) (x : ℕ)
  | force      (n m : Mode) (Z : ANeutralForm)
  | lettuple (l n m : Mode) (Z : ANeutralForm)
                            (W : ANormalForm) (T : AType Mode)
  | app        (n m : Mode) (Z : ANeutralForm) (W : ANormalForm)
  | fst          (m : Mode) (Z : ANeutralForm)
  | snd          (m : Mode) (Z : ANeutralForm)
  | letone     (n m : Mode) (Z : ANeutralForm) (W : ANormalForm) (S : AType Mode)
  | natrec     (n m : Mode) (Z : ANeutralForm) (WZ WS : ANormalForm) (S : AType Mode)
end
end

section
variable {Mode : Type u}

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

namespace ATerm
open ASubst

@[simp]
abbrev down (n m : Mode) (M : ATerm Mode) : ATerm Mode :=
  tuple n m M (one m)

@[simp]
abbrev letdown (l n m : Mode) (M N : ATerm Mode) (T : AType Mode) : ATerm Mode :=
  lettuple l n m M (⟦ weaken ⟧ N) T
end ATerm

namespace ASubst
@[simp]
abbrev single (M : ATerm Mode) : ASubst Mode :=
  extend M id
end ASubst

mutual
  open ANormalForm ANeutralForm

  variable [ModeSpec Mode]

  @[coe, expose, simp]
  def ANormalForm.toATerm : ANormalForm Mode → ATerm Mode
  | susp    n m M     => .susp n m M
  | tuple   n m W0 W1 => .tuple n m W0.toATerm W1.toATerm
  | lam     n m S W   => .lam n m S W.toATerm
  | pair      m W0 W1 => .pair m W0.toATerm W1.toATerm
  | one       m       => .one m
  | top       m       => .top m
  | zero      m       => .zero m
  | succ      m W     => .succ m W.toATerm
  | neutral     Z     => Z.toATerm

  @[coe, expose, simp]
  def ANeutralForm.toATerm : ANeutralForm Mode → ATerm Mode
  | var          m x         => .var m x
  | force      n m Z         => .force n m Z.toATerm
  | lettuple l n m Z W T     => .lettuple l n m Z.toATerm W.toATerm T
  | app        n m Z W       => .app n m Z.toATerm W.toATerm
  | fst          m Z         => .fst m Z.toATerm
  | snd          m Z         => .snd m Z.toATerm
  | letone     n m Z W S     => .letone n m Z.toATerm W.toATerm S
  | natrec     n m Z WZ WS S => .natrec n m Z.toATerm WZ.toATerm WS.toATerm S
end

instance : Coe (ANormalForm Mode) (ATerm Mode) := ⟨ANormalForm.toATerm⟩
instance : Coe (ANeutralForm Mode) (ATerm Mode) := ⟨ANeutralForm.toATerm⟩
end
end
