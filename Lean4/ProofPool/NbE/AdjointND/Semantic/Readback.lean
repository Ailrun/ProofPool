module
import MutualInduction
import Joint

public import ProofPool.NbE.AdjointND.Semantic.Evaluation

/-! Readback from domain to term -/
public section

variable {Mode : Type u}

set_option relaxedAutoImplicit true in
mutual
  open ANormalDomain ANeutralDomain

  inductive ANormalDomain.Readback : ANormalDomain Mode → ℕ → ANormalForm Mode → Prop where
  | up             : (domain (.up n m S) (.susp n m ρ M)).Readback i (.susp n m M)
  | tensor         : (domain S0 D0).Readback i W0 →
                     (domain S1 D1).Readback i W1 →
                     (domain (.tensor n m S0 S1) (.tuple n m D0 D1)).Readback
                       i
                       (.tuple n m W0 W1)
  | arrow          : D.App (.neutral S (.var n i)) D' →
                     (domain T D').Readback i.succ W →
                     (domain (.arrow n m S T) D).Readback i (.lam n m S W)
  | product        : D.Fst D0 →
                     (domain S0 D0).Readback i W0 →
                     D.Snd D1 →
                     (domain S1 D1).Readback i W1 →
                     (domain (.product m S0 S1) D).Readback i (.pair m W0 W1)
  | one            : (domain (.one m) (.one m)).Readback i (.one m)
  | top            : (domain (.top m) D).Readback i (.top m)
  | zero           : (domain (.nat m) (.zero m)).Readback i (.zero m)
  | succ           : (domain (.nat m) D).Readback i W →
                     (domain (.nat m) (.succ m D)).Readback i (.succ m W)
  | up_neutral     : R.Readback i Z →
                     (domain (.up n m S) (.neutral S' R)).Readback i (.neutral Z)
  | tensor_neutral : R.Readback i Z →
                     (domain (.tensor n m S0 S1) (.neutral S' R)).Readback i (.neutral Z)
  | one_neutral    : R.Readback i Z →
                     (domain (.one m) (.neutral S' R)).Readback i (.neutral Z)
  | nat_neutral    : R.Readback i Z →
                     (domain (.nat m) (.neutral S' R)).Readback i (.neutral Z)

  inductive ANeutralDomain.Readback : ANeutralDomain Mode → ℕ → ANeutralForm Mode → Prop
  | var      : (var m x).Readback i (.var m (i - x - 1))
  | force    : R.Readback i Z →
               (force n m R).Readback i (.force n m Z)
  | lettuple : ∀ {ρ : AEnv _},
               R.Readback i Z →
               N.Evaluate
                 ((ρ.extend (.neutral S0 (.var n i))).extend (.neutral S1 (.var m i.succ)))
                 E →
               (domain T E).Readback i.succ.succ W →
               (lettuple l n m R S0 S1 ρ N T).Readback i (.lettuple l n m Z W T)
  | app      : R.Readback i Z →
               U.Readback i W →
               (app n m R U).Readback i (.app n m Z W)
  | fst      : R.Readback i Z →
               (fst m R).Readback i (.fst m Z)
  | snd      : R.Readback i Z →
               (snd m R).Readback i (.snd m Z)
  | letone   : R.Readback i Z →
               (domain S E).Readback i W →
               (letone n m R E S).Readback i (.letone n m Z W S)
  | natrec   : ∀ {ρ : AEnv _},
               R.Readback i Z →
               (domain S EZ).Readback i WZ →
               NS.Evaluate
                 ((ρ.extend (.neutral (.nat n) (.var n i))).extend (.neutral S (.var m i.succ)))
                 ES →
               (domain S ES).Readback i.succ.succ WS →
               (natrec n m R EZ ρ NS S).Readback i (.natrec n m Z WZ WS S)
end

joint {Mode : Type u}
  @[grind →]
  theorem ANormalDomain.Readback.functional {V : ANormalDomain Mode} {i W} :
    V.Readback i W →
    ∀ {W'},
    V.Readback i W' →
    W = W'
  @[grind →]
  theorem ANeutralDomain.Readback.functional {R : ANeutralDomain Mode} {i Z} :
    R.Readback i Z →
    ∀ {Z'},
    R.Readback i Z' →
    Z = Z'
by
  all_goals intros hRel
  mutual_induction hRel, hRel
  all_goals intros _ hRel'; rcases hRel'; grind
end
