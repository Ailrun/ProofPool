module
import MutualInduction
import Joint

public import ProofPool.NbE.AdjointND.Semantic.Defs

/-! Evaluation from term to domain -/
public section

variable {Mode : Type u}

set_option relaxedAutoImplicit true in
mutual
  open ATerm ASubst

  inductive ATerm.Evaluate : ATerm Mode → AEnv _ → ADomain _ → Prop where
  | susp     : (susp n m M).Evaluate ρ (.susp n m ρ M) -- should we use the same ρ?
  | force    : M.Evaluate ρ D →
               D.Force D' →
               (force n m M).Evaluate ρ D'
  | tuple    : M0.Evaluate ρ D0 →
               M1.Evaluate ρ D1 →
               (tuple n m M0 M1).Evaluate ρ (.tuple n m D0 D1)
  | lettuple : M.Evaluate ρ D →
               D.LetTuple m N ρ T E →
               (lettuple l n m M N T).Evaluate ρ E
  | lam      : (lam n m S M).Evaluate ρ (.lam n m ρ M)
  | app      : M.Evaluate ρ D →
               N.Evaluate ρ E →
               D.App E F →
               (app n m M N).Evaluate ρ F
  | pair     : M0.Evaluate ρ D0 →
               M1.Evaluate ρ D1 →
               (pair m M0 M1).Evaluate ρ (.pair m D0 D1)
  | fst      : M.Evaluate ρ D →
               D.Fst D0 →
               (fst m M).Evaluate ρ D0
  | snd      : M.Evaluate ρ D →
               D.Snd D1 →
               (snd m M).Evaluate ρ D1
  | one      : (one m).Evaluate ρ (.one m)
  | letone   : M.Evaluate ρ D →
               N.Evaluate ρ E →
               D.LetOne m E S F →
               (letone n m M N S).Evaluate ρ F
  | top      : (top m).Evaluate ρ (.top m)
  | zero     : (zero m).Evaluate ρ (.zero m)
  | succ     : M.Evaluate ρ D →
               (succ m M).Evaluate ρ (.succ m D)
  | natrec   : M.Evaluate ρ D →
               NZ.Evaluate ρ EZ →
               D.NatRec m EZ ρ NS S F →
               (natrec n m M NZ NS S).Evaluate ρ F
  | subst    : σ.Evaluate ρ φ →
               M.Evaluate φ D →
               (subst M σ).Evaluate ρ D

  inductive ASubst.Evaluate : ASubst _ → AEnv _ → AEnv _ → Prop where
  | id      : id.Evaluate ρ ρ
  | weaken  : weaken.Evaluate ρ ρ.drop
  | extend  : σ.Evaluate ρ φ →
              M.Evaluate ρ D →
              (extend M σ).Evaluate ρ (φ.extend D)
  | compose : τ.Evaluate ρ φ →
              σ.Evaluate φ ψ →
              (compose σ τ).Evaluate ρ ψ

  inductive ADomain.Force : ADomain _ → ADomain _ → Prop where
  | susp    : ∀ {M : ATerm _},
              M.Evaluate ρ D →
              (ADomain.susp n m ρ M).Force D
  | neutral : (ADomain.neutral (.up n m S) R).Force (.neutral S (.force n m R))

  inductive ADomain.LetTuple :
    -- inputs
    ADomain _ →
    Mode →
    ATerm _ →
    AEnv _ →
    AType _ →
    -- output
    ADomain _ →
    Prop
  where
  | tuple   : N.Evaluate ((ρ.extend D0).extend D1) E →
              (ADomain.tuple l n D0 D1).LetTuple m N ρ T E
  | neutral : (ADomain.neutral (.tensor l n S0 S1) R).LetTuple m N ρ T
                                                               (.neutral T
                                                                 (.lettuple l n m R S0 S1 ρ N T))

  inductive ADomain.App : ADomain _ → ADomain _ → ADomain _ → Prop where
  | lam     : ∀ {ρ : AEnv _},
              M.Evaluate (ρ.extend E) F →
              (ADomain.lam n m ρ M).App E F
  | neutral : (ADomain.neutral (.arrow n m S T) R).App E (.neutral T (.app n m R (.domain S E)))

  inductive ADomain.Fst : ADomain _ → ADomain _ → Prop where
  | pair    : (ADomain.pair m D0 D1).Fst D0
  | neutral : (ADomain.neutral (.product m S0 S1) R).Fst (.neutral S0 (.fst m R))

  inductive ADomain.Snd : ADomain _ → ADomain _ → Prop where
  | pair    : (ADomain.pair m D0 D1).Snd D1
  | neutral : (ADomain.neutral (.product m S0 S1) R).Snd (.neutral S1 (.snd m R))

  inductive ADomain.LetOne : ADomain _ → Mode → ADomain _ → AType _ → ADomain _ → Prop where
  | one     : (ADomain.one n).LetOne m E S E
  | neutral : (ADomain.neutral (.one n) R).LetOne m E S (.neutral S (.letone n m R E S))

  inductive ADomain.NatRec :
    -- inputs
    ADomain _ →
    Mode →
    ADomain _ →
    AEnv _ →
    ATerm _ →
    AType _ →
    -- output
    ADomain _ →
    Prop
  where
  | zero    : (ADomain.zero n).NatRec m EZ ρ NS S EZ
  | succ    : D.NatRec m EZ ρ NS S F →
              NS.Evaluate ((ρ.extend D).extend F) ES →
              (ADomain.succ n D).NatRec m EZ ρ NS S ES
  | neutral : (ADomain.neutral (.nat n) R).NatRec m EZ ρ NS S (.neutral S (.natrec n m R EZ ρ NS S))
end

joint {Mode : Type u}
  @[grind →]
  theorem ATerm.Evaluate.functional {M : ATerm Mode} {ρ D} :
    M.Evaluate ρ D →
    ∀ {D'},
    M.Evaluate ρ D' →
    D = D'
  @[grind →]
  theorem ASubst.Evaluate.functional {σ : ASubst Mode} {ρ φ} :
    σ.Evaluate ρ φ →
    ∀ {φ'},
    σ.Evaluate ρ φ' →
    φ = φ'
  @[grind →]
  theorem ADomain.Force.functional {D : ADomain Mode} {D'} :
    D.Force D' →
    ∀ {D''},
    D.Force D'' →
    D' = D''
  @[grind →]
  theorem ADomain.LetTuple.functional {D : ADomain Mode} {m N ρ T E} :
    D.LetTuple m N ρ T E →
    ∀ {E'},
    D.LetTuple m N ρ T E' →
    E = E'
  @[grind →]
  theorem ADomain.App.functional {D : ADomain Mode} {E F} :
    D.App E F →
    ∀ {F'},
    D.App E F' →
    F = F'
  @[grind →]
  theorem ADomain.Fst.functional {D : ADomain Mode} {E} :
    D.Fst E →
    ∀ {E'},
    D.Fst E' →
    E = E'
  @[grind →]
  theorem ADomain.Snd.functional {D : ADomain Mode} {E} :
    D.Snd E →
    ∀ {E'},
    D.Snd E' →
    E = E'
  @[grind →]
  theorem ADomain.LetOne.functional {D : ADomain Mode} {m E S F} :
    D.LetOne m E S F →
    ∀ {F'},
    D.LetOne m E S F' →
    F = F'
  @[grind →]
  theorem ADomain.NatRec.functional {D : ADomain Mode} {m EZ ρ NS S F} :
    D.NatRec m EZ ρ NS S F →
    ∀ {F'},
    D.NatRec m EZ ρ NS S F' →
    F = F'
by
  all_goals intros hRel
  mutual_induction hRel, hRel, hRel, hRel, hRel, hRel, hRel, hRel, hRel
  all_goals intros _ hRel'; rcases hRel'; grind
end
