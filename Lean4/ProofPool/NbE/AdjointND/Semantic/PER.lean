module
public import ProofPool.NbE.AdjointND.Semantic.Readback

/-! Definition of PER model -/
public section

namespace PER
variable (Mode : Type u)

@[expose, simp]
def Top : BinaryRel (ANormalDomain Mode)
| V, V' => ∀ s, ∃ W, V.Readback s W ∧ V'.Readback s W

@[expose, simp]
def Bot : BinaryRel (ANeutralDomain Mode)
| R, R' => ∀ s, ∃ Z, R.Readback s Z ∧ R'.Readback s Z

inductive Up : BinaryRel (ADomain Mode) where
| susp    : Up (.susp n m ρ M) (.susp n m ρ' M)
| neutral : Bot Mode R R' →
            Up (.neutral S R) (.neutral S R')

inductive Tensor (PER0 PER1 : BinaryRel (ADomain Mode)) : BinaryRel (ADomain Mode) where
| tuple   : PER0 D0 D0' →
            PER1 D1 D1' →
            Tensor PER0 PER1 (.tuple n m D0 D1) (.tuple n m D0' D1')
| neutral : Bot Mode R R' →
            Tensor PER0 PER1 (.neutral S R) (.neutral S R')

inductive One : BinaryRel (ADomain Mode) where
| one     : One (.one m) (.one m)
| neutral : Bot Mode R R' →
            One (.neutral S R) (.neutral S R')

inductive Nat : BinaryRel (ADomain Mode) where
| zero    : Nat (.zero m) (.zero m)
| succ    : Nat D D' →
            Nat (.succ m D) (.succ m D')
| neutral : Bot Mode R R' →
            Nat (.neutral S R) (.neutral S R')

@[expose, simp]
def Arrow (PERIn PEROut : BinaryRel (ADomain Mode)) : BinaryRel (ADomain Mode)
| D, D' => ∀ E E', PERIn E E' → ∃ F F', D.App E F ∧ D'.App E' F' ∧ PEROut F F'

@[expose, simp]
def Product (PER0 PER1 : BinaryRel (ADomain Mode)) : BinaryRel (ADomain Mode)
| D, D' => (∃ D0 D0', D.Fst D0 ∧ D'.Fst D0' ∧ PER0 D0 D0') ∧
           (∃ D1 D1', D.Snd D1 ∧ D'.Snd D1' ∧ PER1 D1 D1')
  
end PER

variable {Mode : Type u}

@[expose, reducible, simp]
def PER : AType Mode → BinaryRel (ADomain Mode)
| .up      _ _ _     => PER.Up Mode
| .tensor  _ _ S0 S1 => PER.Tensor Mode (PER S0) (PER S1)
| .arrow   _ _ S T   => PER.Arrow Mode (PER S) (PER T)
| .product   _ S0 S1 => PER.Product Mode (PER S0) (PER S1)
| .one       _       => PER.One Mode
| .top       _       => fun _ _ ↦ True
| .nat       _       => PER.Nat Mode

@[expose, reducible, simp]
def PER.Ctx : AContext Mode → BinaryRel (AEnv Mode)
| [],             ρ, ρ' => True
| ⟨m, r, S⟩ :: Γ, ρ, ρ' =>
  (ρ.length > 0) ∧ (ρ'.length > 0) ∧
  ((h : ρ.length > 0) → (h' : ρ'.length > 0) → PER S ρ[0] ρ'[0] ∧ PER.Ctx Γ ρ.drop ρ'.drop)

namespace PER
instance Top.Symm : Std.Symm (Top Mode) where
  symm _ _ h s := by rcases h s with ⟨_, _, _⟩; solve_by_elim

instance Top.IsTrans : IsTrans _ (Top Mode) where
  trans _ _ _ h0 h1 s := by
    rcases h0 s with ⟨W0, _, _⟩
    rcases h1 s with ⟨W1, _, _⟩
    have heq : W0 = W1 := by grind
    subst_eqs
    solve_by_elim

instance Bot.Symm : Std.Symm (Bot Mode) where
  symm _ _ h s := by rcases h s with ⟨_, _, _⟩; solve_by_elim

instance Bot.IsTrans : IsTrans _ (Bot Mode) where
  trans _ _ _ h0 h1 s := by
    rcases h0 s with ⟨W0, _, _⟩
    rcases h1 s with ⟨W1, _, _⟩
    have heq : W0 = W1 := by grind
    subst_eqs
    solve_by_elim

instance Up.Symm : Std.Symm (Up Mode) where
  symm _ _ h := by rcases h <;> solve_by_elim [Std.Symm.symm]

instance Up.IsTrans : IsTrans _ (Up Mode) where
  trans _ _ _ h0 h1 := by
    rcases h0 <;> rcases h1 <;> solve_by_elim [IsTrans.trans]

instance Tensor.Symm {PER0 PER1 : BinaryRel (ADomain Mode)}
                     [Std.Symm PER0] [Std.Symm PER1] : Std.Symm (Tensor _ PER0 PER1) where
  symm _ _ h := by rcases h <;> solve_by_elim [Std.Symm.symm]

instance Tensor.IsTrans {PER0 PER1 : BinaryRel (ADomain Mode)}
                        [IsTrans _ PER0] [IsTrans _ PER1] : IsTrans _ (Tensor _ PER0 PER1) where
  trans _ _ _ h0 h1 := by
    rcases h0 <;> rcases h1 <;> constructor <;> solve_by_elim [IsTrans.trans]

instance One.Symm : Std.Symm (One Mode) where
  symm _ _ h := by rcases h <;> solve_by_elim [Std.Symm.symm]

instance One.IsTrans : IsTrans _ (One Mode) where
  trans _ _ _ h0 h1 := by
    rcases h0 <;> rcases h1 <;> solve_by_elim [IsTrans.trans]

instance Nat.Symm : Std.Symm (Nat Mode) where
  symm _ _ h := by induction h <;> solve_by_elim [Std.Symm.symm]

instance Nat.IsTrans : IsTrans _ (Nat Mode) where
  trans _ _ D'' h0 h1 := by
    induction h0 generalizing D'' <;>
      rcases h1 <;> solve_by_elim [IsTrans.trans]

instance Arrow.Symm {PERIn PEROut : BinaryRel (ADomain Mode)}
                    [Std.Symm PERIn] [Std.Symm PEROut] : Std.Symm (Arrow _ PERIn PEROut) where
  symm _ _ h E' E _ := by
    obtain ⟨F, F', _, _, _⟩ := h E E' (by solve_by_elim [Std.Symm.symm])
    exists F', F; and_intros <;> solve_by_elim [Std.Symm.symm]

instance Arrow.IsTrans {PERIn PEROut : BinaryRel (ADomain Mode)}
                       [Std.Symm PERIn] [IsTrans _ PERIn] [IsTrans _ PEROut] :
  IsTrans _ (Arrow _ PERIn PEROut)
where
  trans _ _ _ h0 h1 E E'' _ := by
    obtain ⟨F, F'0, _, _, _⟩ := h0 E E'' (by solve_by_elim [IsTrans.trans])
    obtain ⟨F'1, F'', _, _, _⟩ := h1 E'' E'' (by solve_by_elim [Std.Symm.symm, IsTrans.trans])
    have heq : F'0 = F'1 := by grind
    subst_eqs
    exists F, F''; and_intros <;> solve_by_elim [IsTrans.trans]

instance Product.Symm {PER0 PER1 : BinaryRel (ADomain Mode)}
                      [Std.Symm PER0] [Std.Symm PER1] : Std.Symm (Product _ PER0 PER1) where
  symm _ _ := by
    rintro ⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩⟩
    and_intros <;> refine ⟨_, _, by and_intros <;> solve_by_elim [Std.Symm.symm]⟩

instance Product.IsTrans {PER0 PER1 : BinaryRel (ADomain Mode)}
                         [IsTrans _ PER0] [IsTrans _ PER1] : IsTrans _ (Product _ PER0 PER1) where
  trans _ _ _ := by
    rintro ⟨⟨D0, D0'0, _, _, _⟩, ⟨D1, D1'0, _, _, _⟩⟩
    rintro ⟨⟨D0'1, D0'', _, _, _⟩, ⟨D1'1, D1'', _, _, _⟩⟩
    have heq0 : D0'0 = D0'1 := by grind
    have heq1 : D1'0 = D1'1 := by grind
    subst_eqs
    and_intros <;> refine ⟨_, _, by and_intros <;> solve_by_elim [IsTrans.trans]⟩

instance Symm {S : AType Mode} : Std.Symm (PER S) where
  symm D D' h := by
    induction S generalizing D D' <;> simp_all only [PER]
    case' up                =>
      have : Std.Symm (PER _) := ⟨by assumption⟩
    case' tensor S0 S1 _ _  =>
      have : Std.Symm (PER S0) := ⟨by assumption⟩
      have : Std.Symm (PER S1) := ⟨by assumption⟩
    case' arrow S T _ _     =>
      have : Std.Symm (PER S) := ⟨by assumption⟩
      have : Std.Symm (PER T) := ⟨by assumption⟩
    case' product S0 S1 _ _ =>
      have : Std.Symm (PER S0) := ⟨by assumption⟩
      have : Std.Symm (PER S1) := ⟨by assumption⟩
    all_goals solve_by_elim [Std.Symm.symm]

instance IsTrans {S : AType Mode} : _root_.IsTrans _ (PER S) where
  trans D D' D'' h0 h1 := by
    induction S generalizing D D' D'' <;> simp_all only [PER]
    case' up                =>
      have : _root_.IsTrans _ (PER _) := ⟨by assumption⟩
    case' tensor S0 S1 _ _  =>
      have : _root_.IsTrans _ (PER S0) := ⟨by assumption⟩
      have : _root_.IsTrans _ (PER S1) := ⟨by assumption⟩
    case' arrow S T _ _     =>
      have : _root_.IsTrans _ (PER S) := ⟨by assumption⟩
      have : _root_.IsTrans _ (PER T) := ⟨by assumption⟩
    case' product S0 S1 _ _ =>
      have : _root_.IsTrans _ (PER S0) := ⟨by assumption⟩
      have : _root_.IsTrans _ (PER S1) := ⟨by assumption⟩
    all_goals solve_by_elim [IsTrans.trans]
end PER
end
