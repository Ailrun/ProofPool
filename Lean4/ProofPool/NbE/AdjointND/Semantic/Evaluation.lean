module
public import ProofPool.NbE.AdjointND.Semantic.Defs

/-! Evaluation from term to domain -/
public section

variable {Mode : Type u} [ModeSpec Mode]

local notation "AD " M:36 => ADomain (Mode := M)
local notation "AE " M:36 => AEnv (Mode := M)

set_option relaxedAutoImplicit true in
mutual
  inductive ATerm.Evaluate : ATerm (Mode := Mode) → AE Mode → AD Mode → Prop where
  | susp     : ATerm.Evaluate (.susp n m M) ρ (.susp n m ρ M) -- should we use the same ρ?
  | force    : ATerm.Evaluate M ρ D →
               ForceDomain D D' →
               ATerm.Evaluate (.force n m M) ρ D'
  | tuple    : ATerm.Evaluate M0 ρ D0 →
               ATerm.Evaluate M1 ρ D1 →
               ATerm.Evaluate (.tuple n m M0 M1) ρ (.tuple n m D0 D1)
  | lettuple : ATerm.Evaluate M ρ D →
               LetTupleDomain D m N ρ T E →
               ATerm.Evaluate (.lettuple l n m M N T) ρ D'
  | lam      : ATerm.Evaluate (.lam n m S M) ρ (.lam n m ρ M)
  | app      : ATerm.Evaluate M ρ D →
               ATerm.Evaluate N ρ E →
               AppDomain D E F →
               ATerm.Evaluate (.app n m M N) ρ F
  | pair     : ATerm.Evaluate M0 ρ D0 →
               ATerm.Evaluate M1 ρ D1 →
               ATerm.Evaluate (.pair m M0 M1) ρ (.pair m D0 D1)
  | fst      : ATerm.Evaluate M ρ D →
               FstDomain D D0 →
               ATerm.Evaluate (.fst m M) ρ D0
  | snd      : ATerm.Evaluate M ρ D →
               FstDomain D D1 →
               ATerm.Evaluate (.snd m M) ρ D1
  | one      : ATerm.Evaluate (.one m) ρ (.one m)
  | letone   : ATerm.Evaluate M ρ D →
               ATerm.Evaluate N ρ E →
               LetOneDomain D m E S F →
               ATerm.Evaluate (.letone n m M N S) ρ F
  | top      : ATerm.Evaluate (.top m) ρ (.top m)
  | zero     : ATerm.Evaluate (.zero m) ρ (.zero m)
  | succ     : ATerm.Evaluate M ρ D →
               ATerm.Evaluate (.succ m M) ρ (.succ m D)
  | natrec   : ATerm.Evaluate M ρ D →
               ATerm.Evaluate NZ ρ EZ →
               NatRecDomain D m EZ NS ρ S F →
               ATerm.Evaluate (.natrec n m M NZ NS S) ρ F
  | subst    : ASubst.Evaluate σ ρ φ →
               ATerm.Evaluate M φ D →
               ATerm.Evaluate (.subst M σ) ρ D

  inductive ASubst.Evaluate : ASubst (Mode := Mode) → AE Mode → AE Mode → Prop where
  | id      : ASubst.Evaluate .id ρ ρ
  | weaken  : ASubst.Evaluate .weaken ρ (AEnv.drop ρ)
  | extend  : ASubst.Evaluate σ ρ φ →
              ATerm.Evaluate M ρ D →
              ASubst.Evaluate (.extend M σ) ρ (AEnv.extend φ D)
  | compose : ASubst.Evaluate τ ρ φ →
              ASubst.Evaluate σ φ ψ →
              ASubst.Evaluate (.compose σ τ) ρ ψ

  inductive ForceDomain : AD Mode → AD Mode → Prop where
  | susp    : ATerm.Evaluate M ρ D →
              ForceDomain (.susp n m ρ M) D
  | neutral : ForceDomain (.neutral (.up n m S) R) (.neutral S (.force n m R))

  inductive LetTupleDomain :
    -- inputs
    AD Mode →
    Mode →
    ATerm (Mode := Mode) →
    AE Mode →
    AType (Mode := Mode) →
    -- output
    AD Mode →
    Prop
  where
  | tuple   : ATerm.Evaluate N (AEnv.extend (AEnv.extend ρ D0) D1) E →
              LetTupleDomain (.tuple l n D0 D1) m N ρ T E
  | neutral : LetTupleDomain (.neutral (.tensor l n S0 S1) R) m N ρ T
                             (.neutral T (.lettuple l n m R ρ N))

  inductive AppDomain : AD Mode → AD Mode → AD Mode → Prop where
  | lam     : ATerm.Evaluate M (AEnv.extend ρ E) F →
              AppDomain (.lam n m ρ M) E D0
  | neutral : AppDomain (.neutral (.arrow n m S T) R) E (.neutral T (.app n m R (.domain S E)))

  inductive FstDomain : AD Mode → AD Mode → Prop where
  | pair    : FstDomain (.pair m D0 D1) D0
  | neutral : FstDomain (.neutral (.product m S0 S1) R) (.neutral S0 (.fst m R))

  inductive SndDomain : AD Mode → AD Mode → Prop where
  | pair    : SndDomain (.pair m D0 D1) D1
  | neutral : SndDomain (.neutral (.product m S0 S1) R) (.neutral S1 (.snd m R))

  inductive LetOneDomain : AD Mode → Mode → AD Mode → AType (Mode := Mode) → AD Mode → Prop where
  | one     : LetOneDomain (.one n) m E T E
  | neutral : LetOneDomain (.neutral (.one n) R) m E T (.neutral T (.letone n m R E))

  inductive NatRecDomain :
    -- inputs
    AD Mode →
    Mode →
    AD Mode →
    ATerm (Mode := Mode) →
    AE Mode →
    AType (Mode := Mode) →
    -- output
    AD Mode →
    Prop
  where
  | zero    : NatRecDomain (.zero n) m EZ NS ρ S EZ
  | succ    : NatRecDomain D m EZ NS ρ S F →
              ATerm.Evaluate NS (AEnv.extend (AEnv.extend ρ D) F) ES →
              NatRecDomain (.succ n D) m EZ NS ρ S ES
  | neutral : NatRecDomain (.neutral (.nat n) R) m EZ NS ρ S (.neutral S (.natrec n m R EZ ρ NS))
end
