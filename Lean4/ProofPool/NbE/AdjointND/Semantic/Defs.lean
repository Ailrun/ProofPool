module
public import ProofPool.NbE.AdjointND.Syntax

/-! Definitions for semantic objects -/
public section

variable {Mode : Type u} [ModeSpec Mode]

mutual
  inductive ADomain where
  | susp    (n m : Mode) (ρ : List ADomain) (M : ATerm (Mode := Mode))
  | tuple   (n m : Mode) (D0 D1 : ADomain)
  | lam     (n m : Mode) (ρ : List ADomain) (M : ATerm (Mode := Mode))
  | pair      (m : Mode) (D0 D1 : ADomain)
  | one       (m : Mode)
  | top       (m : Mode)
  | zero      (m : Mode)
  | succ      (m : Mode) (D : ADomain)
  | neutral              (S : AType (Mode := Mode)) (R : ANeutralDomain)

  inductive ANeutralDomain where
  | var          (m : Mode) (x : ℕ)
  | force      (n m : Mode) (R : ANeutralDomain)
  | lettuple (l n m : Mode) (R : ANeutralDomain) (ρ : List ADomain) (M : ATerm (Mode := Mode))
  | app        (n m : Mode) (R : ANeutralDomain) (V : ANormalDomain)
  | fst          (m : Mode) (R : ANeutralDomain)
  | snd          (m : Mode) (R : ANeutralDomain)
  | letone     (n m : Mode) (R : ANeutralDomain) (D : ADomain)
  | natrec     (n m : Mode) (R : ANeutralDomain)
                            (D : ADomain)
                            (ρ : List ADomain) (M : ATerm (Mode := Mode))

  inductive ANormalDomain where
  | domain (S : AType (Mode := Mode)) (D : ADomain)
end

@[simp]
abbrev AEnv := List (ADomain (Mode := Mode))

namespace AEnv
@[simp]
abbrev empty : AEnv (Mode := Mode) := []

@[expose, simp]
def extend : AEnv (Mode := Mode) → ADomain (Mode := Mode) → AEnv (Mode := Mode) := flip .cons

@[expose, simp]
def drop : AEnv (Mode := Mode) → AEnv (Mode := Mode)
| []     => []
| _ :: ρ => ρ

@[simp]
theorem drop_extend_cancel : drop (extend ρ D) = ρ := by rfl
end AEnv
end
