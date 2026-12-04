module
public import ProofPool.NbE.AdjointND.Syntax

/-! Definitions for semantic objects -/
public section

section
variable (Mode : Type u)

mutual
  inductive ADomain where
  | susp    (n m : Mode) (ρ : List ADomain) (M : ATerm Mode)
  | tuple   (n m : Mode) (D0 D1 : ADomain)
  | lam     (n m : Mode) (ρ : List ADomain) (M : ATerm Mode)
  | pair      (m : Mode) (D0 D1 : ADomain)
  | one       (m : Mode)
  | top       (m : Mode)
  | zero      (m : Mode)
  | succ      (m : Mode) (D : ADomain)
  | neutral              (S : AType Mode) (R : ANeutralDomain)

  inductive ANeutralDomain where
  | var          (m : Mode) (x : ℕ)
  | force      (n m : Mode) (R : ANeutralDomain)
  | lettuple (l n m : Mode) (R : ANeutralDomain) (S0 S1 : AType Mode)
                            (ρ : List ADomain) (N : ATerm Mode) (T : AType Mode)
  | app        (n m : Mode) (R : ANeutralDomain) (U : ANormalDomain)
  | fst          (m : Mode) (R : ANeutralDomain)
  | snd          (m : Mode) (R : ANeutralDomain)
  | letone     (n m : Mode) (R : ANeutralDomain) (E : ADomain) (S : AType Mode)
  | natrec     (n m : Mode) (R : ANeutralDomain)
                            (EZ : ADomain)
                            (ρ : List ADomain) (NS : ATerm Mode) (S : AType Mode)

  inductive ANormalDomain where
  | domain (S : AType Mode) (D : ADomain)
end

@[expose, reducible, simp]
def AEnv := List (ADomain Mode)
end

namespace AEnv
variable {Mode : Type u}

@[simp]
abbrev empty : AEnv Mode := []

@[expose, simp]
def extend : AEnv Mode → ADomain Mode → AEnv Mode := flip .cons

@[expose, simp]
def drop : AEnv Mode → AEnv Mode
| []     => []
| _ :: ρ => ρ

@[simp]
theorem drop_extend_cancel {ρ : AEnv _} : (ρ.extend D).drop = ρ := by rfl
end AEnv
end
