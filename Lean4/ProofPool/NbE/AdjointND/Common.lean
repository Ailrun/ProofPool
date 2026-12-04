module
public import Mathlib.Basic.Rel

/-! Common extra definitions -/
public abbrev BinaryRel (A : Type u) := A → A → Prop

public abbrev TernaryRel (A : Type u) := A → A → A → Prop
