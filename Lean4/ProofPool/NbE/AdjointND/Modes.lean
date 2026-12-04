module
import all Init.Data.Bool
import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Monotone.Defs

public import ProofPool.NbE.AdjointND.Common

/-! Mode specification -/
public section
inductive StructuralRule
  | Wk
  | Co
  deriving DecidableEq, Repr

attribute [local instance] boolPredToPred in
class ModeSpec (Mode : Type u) extends Preorder Mode where
  sig : StructuralRule → Mode → Bool

  sig_mono : ∀ r, Monotone (sig r : Mode → Prop)

namespace ModeSpec
variable {Mode : Type u} [ModeSpec Mode]

@[expose]
def admits (r : StructuralRule) (m : Mode) : Prop := sig r m

theorem admits_mono : ∀ r, Monotone (admits r : Mode → Prop) := sig_mono
end ModeSpec
end
