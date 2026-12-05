module
import MutualInduction
import Joint

public import ProofPool.NbE.AdjointND.Syntax.Typing

/-! Definition of (runtime) conversions -/
public section

variable {Mode : Type u} [ModeSpec Mode]

mutual
  open ATerm ASubst

  inductive ATerm.Conv : AContext Mode → Mode → AType Mode → BinaryRel (ATerm Mode) where
  | var.cong       : (h : x < Γ.length) →
                     Γ[x] = (m, (.uo, S)) →
                     Conv Γ m S (var m x) (var m x)
  | tuple.cong     : Γ ≡ Γ0 ⋈ Γ1 →
                     Conv Γ0 n S0 M0 M0' →
                     Conv Γ1 m S1 M1 M1' →
                     Conv Γ m (.tensor n m S0 S1) (tuple n m M0 M1) (tuple n m M0' M1')
  | tuple.subst    : Δ ≡ Δ0 ⋈ Δ1 →
                     Γ ⊢s σ ∷ Δ →
                     Δ0 ⊢⟨ n ⟩ M0 ∷ S0 →
                     Δ1 ⊢⟨ m ⟩ M1 ∷ S1 →
                     Conv Γ m (.tensor n m S0 S1) (⟦ σ ⟧ tuple n m M0 M1)
                                                  (tuple n m (⟦ σ ⟧ M0) (⟦ σ ⟧ M1))
  | lettuple.cong  : Γ ≡ Γ0 ⋈ Γ1 →
                     Conv Γ0 n (.tensor l n S0 S1) M M' →
                     Conv Γ1 m T N N' →
                     Conv Γ m T (lettuple l n m M N T) (lettuple l n m M' N' T)
  | lettuple.subst : Δ ≡ Δ0 ⋈ Δ1 →
                     Γ ⊢s σ ∷ Δ →
                     Δ0 ⊢⟨ n ⟩ M ∷ .tensor l n S0 S1 →
                     ⟨n, .uo, S1⟩ :: ⟨l, .uo, S0⟩ :: Δ1 ⊢⟨ m ⟩ N ∷ T →
                     Conv Γ m T (⟦ σ ⟧ lettuple l n m M N T)
                                (lettuple l n m (⟦ σ ⟧ M) (⟦ σ ⟧ N) T)
  | tensor.beta    : Γ ≡ Γ0 ⋈ Γ1 →
                     Γ0 ≡ Γ00 ⋈ Γ01 →
                     Γ00 ⊢⟨ l ⟩ M0 ∷ S0 →
                     Γ01 ⊢⟨ n ⟩ M1 ∷ S1 →
                     ⟨n, .uo, S1⟩ :: ⟨l, .uo, S0⟩ :: Γ1 ⊢⟨ m ⟩ M1 ∷ S1 →
                     Conv Γ m T (lettuple l n m (tuple l n M0 M1) N T)
                                (⟦ ASubst.extend M1 (.single M0) ⟧ N)
  | pair.cong      : Γ ≡ Γ0 ⋈ Γ1 →
                     Γ0 ⊢⟨ m ⟩ M0 ∷ S0 →
                     Γ1 ⊢⟨ m ⟩ M1 ∷ S1 →
                     Conv Γ m (.product m S0 S1) (pair m M0 M1) (pair m M0' M1')
  | pair.subst     : Δ ≡ Δ0 ⋈ Δ1 →
                     Γ ⊢s σ ∷ Δ →
                     Δ0 ⊢⟨ m ⟩ M0 ∷ S0 →
                     Δ1 ⊢⟨ m ⟩ M1 ∷ S1 →
                     Conv Γ m (.product m S0 S1) (⟦ σ ⟧ pair m M0 M1) (pair m (⟦ σ ⟧ M0) (⟦ σ ⟧ M1))
  | fst.cong       : Conv Γ m (.product m S0 S1) M M' →
                     Conv Γ m S0 (fst m M) (fst m M')
  | fst.subst      : Γ ⊢s σ ∷ Δ →
                     Γ ⊢⟨ m ⟩ M ∷ .product m S0 S1 →
                     Conv Γ m S0 (⟦ σ ⟧ fst m M) (fst m (⟦ σ ⟧ M))
  | snd.cong       : Conv Γ m (.product m S0 S1) M M' →
                     Conv Γ m S1 (snd m M) (snd m M')
  | snd.subst      : Γ ⊢s σ ∷ Δ →
                     Γ ⊢⟨ m ⟩ M ∷ .product m S0 S1 →
                     Conv Γ m S1 (⟦ σ ⟧ snd m M) (snd m (⟦ σ ⟧ M))
  | product.beta0  : Γ ≡ Γ0 ⋈ Γ1 →
                     Γ0 ⊢⟨ m ⟩ M0 ∷ S0 →
                     Γ1 ⊢⟨ m ⟩ M1 ∷ S1 →
                     Conv Γ m S0 (fst m (pair m M0 M1)) M0
  | product.beta1  : Γ ≡ Γ0 ⋈ Γ1 →
                     Γ0 ⊢⟨ m ⟩ M0 ∷ S0 →
                     Γ1 ⊢⟨ m ⟩ M1 ∷ S1 →
                     Conv Γ m S1 (snd m (pair m M0 M1)) M1
  | product.eta    : Γ ⊢⟨ m ⟩ M ∷ .product m S0 S1 →
                     Conv Γ m (.product m S0 S1) M (pair m (fst m M) (snd m M))
end
end
