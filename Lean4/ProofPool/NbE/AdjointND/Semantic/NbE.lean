module
public import ProofPool.NbE.AdjointND.Semantic.Readback

/-! Definition of NbE relation -/
public section
variable {Mode : Type u}

inductive AContext.InitialEnv : AContext Mode → AEnv Mode → Prop where
| nil  : InitialEnv [] AEnv.empty
| cons : InitialEnv Γ ρ →
         InitialEnv (⟨m, r, S⟩ :: Γ) (ρ.extend (.neutral S (.var m Γ.length)))

open ANormalDomain in
inductive NbE : AContext Mode → AType Mode → ATerm Mode → ANormalForm Mode → Prop where
| run : Γ.InitialEnv ρ →
        M.Evaluate ρ D →
        (domain S D).Readback Γ.length W →
        NbE Γ S M W
end
