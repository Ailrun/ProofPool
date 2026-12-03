module
public import ProofPool.NbE.AdjointND.Usage

/-! Definition of syntactic objects -/
public section

variable {Mode : Type u} [ModeSpec Mode]

inductive AType where
-- Inter-mode types
| up      (n m : Mode) (S : AType)
| tensor  (n m : Mode) (S0 S1 : AType)
| arrow   (n m : Mode) (S T : AType)
-- Intra-mode types
| product   (m : Mode) (S T : AType)
| one       (m : Mode)
| top       (m : Mode)
| nat       (m : Mode)

abbrev AContext := List (Mode × Usage × AType (Mode := Mode))

mutual
  inductive ATerm where
  -- Variables
  | var          (m : Mode) (x : ℕ)
  -- up terms
  | susp       (n m : Mode) (M : ATerm)
  | force      (n m : Mode) (M : ATerm)
  -- tensor terms
  | tuple      (n m : Mode) (M0 M1 : ATerm)
  | lettuple (l n m : Mode) (M N : ATerm) (T : AType (Mode := Mode)) 
  -- arr terms
  | lam        (n m : Mode) (S : AType (Mode := Mode)) (M : ATerm)
  | app        (n m : Mode) (M N : ATerm)
  -- product terms
  | pair         (m : Mode) (M N : ATerm)
  | fst          (m : Mode) (M : ATerm)
  | snd          (m : Mode) (M : ATerm)
  -- one terms
  | one          (m : Mode)
  | letone     (n m : Mode) (M N : ATerm) (S : AType (Mode := Mode)) 
  -- top terms
  | top          (m : Mode)
  -- nat terms
  | zero         (m : Mode)
  | succ         (m : Mode) (M : ATerm)
  | natrec     (n m : Mode) (M : ATerm) (NZ NS : ATerm) (S : AType (Mode := Mode)) 
  -- Explicit substitutions
  | subst                   (M : ATerm) (σ : ASubst)

  inductive ASubst where
  | id
  | weaken
  | extend (M : ATerm) (σ : ASubst)
  | compose            (σ τ : ASubst)
end
end
