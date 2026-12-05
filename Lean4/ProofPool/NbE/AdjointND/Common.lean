module
public import Mathlib.Basic.Rel

/-! Common extra definitions -/

/-- Relation that takes A once. This is also called `Pred`icate -/
public abbrev UnaryRel (A : Sort u) := A → Prop

/-- Relation that takes A twice. This is also called just `Rel`ation -/
public abbrev BinaryRel (A : Sort u) := A → A → Prop

/-- Relation that takes A three times -/
public abbrev TernaryRel (A : Sort u) := A → A → A → Prop
