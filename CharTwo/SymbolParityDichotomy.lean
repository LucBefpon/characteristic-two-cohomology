import CharTwo.SymbolParityHopf

/-! # Detecting the nontrivial central subgroup on the character lattice -/
noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K]
    {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

theorem zetaHom_pull_odd {a : F.P} (ha : ¬ Even (d.height a)) :
    d.zetaHom.pull (F.T.charLift a) = MuTwo.t K := by
  let x := (MuTwo.group K).generic
  let z := MuTwo.points K _ x
  change (d.zetaHom.point x).eval (F.T.charLift a) = _
  rw [d.zetaHom_point]
  change (d.zetaTorus _ z).eval (F.T.characterCoord a) = _
  have hm : d.height a ≡ 1 [ZMOD 2] := by
    rw [Int.even_iff] at ha
    change d.height a % 2 = 1 % 2
    omega
  rw [d.zetaTorus_eval,zeta_power z hm,zpow_one]
  rfl

theorem zetaHom_immersion {a : F.P} (ha : ¬ Even (d.height a)) : d.zetaHom.ClosedImmersion := by
  let e := Polynomial.aeval (R := K) (F.T.charLift a)
  have he : d.zetaHom.pull.comp e = MuTwo.quotient K := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply,show e Polynomial.X = F.T.charLift a from Polynomial.aeval_X _]
    exact d.zetaHom_pull_odd ha
  intro y
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (MuTwo.ideal K) y
  exact ⟨e p,DFunLike.congr_fun he p⟩

variable [CharP K 2]

/-- The central morphism is a closed immersion exactly when the sign occurs
on the full lattice. The odd cohomology criterion uses the smaller Γ. -/
theorem zetaHom_immersion_iff :
    d.zetaHom.ClosedImmersion ↔ ∃ a : F.P, ¬ Even (d.height a) := by
  refine ⟨fun h => ?_,fun ⟨_,ha⟩ => d.zetaHom_immersion ha⟩
  by_contra! he
  let e := MuTwo.points K (Symbol.Jets.Trunc K 2)
  have hz : d.zetaHom.point (e.symm (Parity.sign K)) = 1 := by
    rw [d.zetaHom_point]
    exact d.zeta_trivial he _
  have hu := h.injective (hz.trans (map_one _).symm)
  apply Parity.sign_ne K
  exact congrArg Subtype.val (e.apply_symm_apply (Parity.sign K) |>.symm.trans
    ((congrArg e hu).trans (map_one e)))

theorem zetaHom_alternative :
    d.zetaHom.ClosedImmersion ∨
      ∀ (R : Type) [CommRing R] [Algebra K R] (x : (MuTwo.group K).Point R),
        d.zetaHom.point x = 1 := by
  by_cases hh : ∀ a : F.P, Even (d.height a)
  · right
    intro R _ _ x
    rw [d.zetaHom_point]
    exact d.zeta_trivial hh _
  exact Or.inl (d.zetaHom_immersion_iff.mpr (not_forall.mp hh))

end CharTwo.AffineGroup.Flag.Data
