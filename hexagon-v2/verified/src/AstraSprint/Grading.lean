import ExtensionA204.SplittingUpgrades

/-!
# Automatic grading and factorization for Levi restrictions

Public v1, lines 1488–1509 and 1679–1700.  Work over an algebraically
closed field of characteristic two. The arguments use the actual adjoint
action, the orbit characterization of the grading and the derived Ext rings.
-/

namespace CharTwo.AstraSprint.Grading
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.SplittingUpgrades
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {L : AffineGroup K A} {G : AffineGroup K B}
  {F : L.Flag} {d : F.Data}

omit [IsAlgClosed K] in
private theorem orbit_eval (red : L.Reductive) (v : L.lie) (hv : L.rsq v = 0)
    (b : L.FirstExt) (g : L.Point K) :
    g.eval ((L.coneAction red.smooth).pullOrbit (coneEval v hv)
      red.extEvaluation.toAlgHom b) =
    coneEval (localAd g v) (by rw [localAd_sq, hv, map_zero]) (red.extEvaluation b).val := by
  rw [AlgebraAction.pullOrbit_apply, AlgebraAction.orbitAt_eval,
    coneEval_translate red.smooth v hv g _ rfl, AlgHom.comp_apply]
  rfl

omit [IsAlgClosed K] in
private theorem scale_poly {q : ℕ} {P : L.Q}
    (hP : P ∈ MvPolynomial.homogeneousSubmodule L.Index K q) (x : L.lie) (c : K) :
    L.model.atVector (c • x) P = c^q * L.model.atVector x P := by
  rw [Restricted.atVector, Restricted.atVector, map_smul]
  exact ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hP).aeval_smul _ _

/-- The zero weight for the cascade cocharacter in the fixed space is
central. Its squared matrix coefficients have cohomological degree zero. -/
theorem weight_zero_central (red : L.Reductive) (r : d.CascadeParameters)
    {v : L.lie} (hfix : ∀ g : L.Point K, localAd g r.X = r.X → localAd g v = v)
    (heta : ∀ z : Kˣ, localAd (F.T.τ (cocharacter d.η z))⁻¹ v = v) :
    ∀ g : L.Point K, localAd g v = v := by
  let := red.domain
  obtain ⟨_, hx, _, o⟩ := (d.orbits red).manuscript r
  intro g
  apply L.lieBasis.ext_elem
  intro i
  let a : A := localOrbit (G := L) v (MvPolynomial.X i)
  have ha : a ∈ L.rightInvariants ((L.coneAction red.smooth).stabilizer (coneEval r.X hx)) := by
    intro h hh
    apply L.separating_of_smooth red.smooth
    intro k
    change L.regular (L.regularR h a) k = L.regular a k
    rw [L.regular_right]
    change (k * h).eval a = k.eval a
    rw [localOrbit_eval, localOrbit_eval, localAd_mul,
      hfix h ((mem_cone_stabilizer_iff red.smooth hx h).mp hh)]
  have hdeg : d.EtaDegree 0 (a^2) := by
    intro k z
    rw [map_pow, map_pow, localOrbit_eval, localOrbit_eval, localAd_mul, heta,
      Nat.mul_zero, pow_zero, one_mul]
  obtain ⟨b, hb, he⟩ := (o.degree 0 (a^2)).mpr ⟨⟨a,ha,rfl⟩, hdeg⟩
  change (L.coneAction red.smooth).pullOrbit (coneEval r.X hx)
    red.extEvaluation.toAlgHom b = a^2 at he
  obtain ⟨P,hP,heP⟩ := (red.extEvaluation_degree 0 b).mpr hb
  change L.polyD.restrict P = (red.extEvaluation b).val at heP
  have hc (k : L.Point K) : k.eval (a^2) = L.model.atVector 0 P := by
    rw [← he, orbit_eval, ← heP, coneEval_poly]
    have ht := scale_poly (L := L) hP (localAd k r.X) 0
    rw [zero_smul, pow_zero, one_mul] at ht
    exact ht.symm
  have h := (hc g).trans (hc 1).symm
  rw [map_pow, map_pow, localOrbit_eval, localOrbit_eval, localAd_one,
    Restricted.atVector_X, Restricted.atVector_X] at h
  exact frobenius_inj K 2 h

private theorem component_action (k : ℤ) (v : L.lie) (z : Kˣ) :
    localAd (F.T.τ (cocharacter d.η z))⁻¹ (etaComponent d k v) =
      (↑(z ^ (-k)) : K) • etaComponent d k v := by
  unfold etaComponent
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hμk := (Finset.mem_filter.mp hμ).2
  have hwμ := d.adEig.mp (d.adSplit.weight_proj μ v)
  rw [← map_inv]
  change localAd (F.T.τ (cocharacter d.η z)⁻¹) (d.adSplit.proj μ v) = _
  rw [hwμ, character_inv, character_pair, zpow_neg]
  change (↑((z ^ d.degree μ)⁻¹) : K) • d.weightProj μ v = _
  rw [hμk]

/-- A polynomial limit argument in the restricted Lie algebra. -/
private theorem square_limit (a b : L.lie)
    (h : ∀ z : Kˣ, L.rsq (a + (z : K)^2 • b) = 0) : L.rsq a = 0 := by
  apply Subtype.ext
  apply Dual.ext
  intro t
  let l := L.jetCovector t
  have he : C (l (L.rsq a)) + (X^2)^2 * C (l (L.rsq b)) +
      X^2 * C (l (L.model.ad a b)) = (0 : K[X]) := by
    apply poly_units_ext
    intro z
    have hz := congrArg l (h z)
    rw [lie_rsq_add_ad, ← L.model_rsq ((z : K)^2 • b), L.model.squareMap_smul,
      L.model_rsq, map_smul, map_add, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, map_zero] at hz
    simp only [eval_add, eval_C, eval_mul, eval_pow, eval_X, eval_zero]
    exact hz
  have h0 := congrArg (eval (0 : K)) he
  change l (L.rsq a) = 0
  simpa only [eval_add, eval_C, eval_mul, eval_pow, eval_X, eval_zero, zero_pow (by decide : 2 ≠ 0),
    zero_mul, add_zero] using h0

/-- A fixed vector transforms as an affine function of the squared parameter.
Its constant term is central. -/
theorem affine_eta (red : L.Reductive) (r : d.CascadeParameters) {v : L.lie}
    (hfix : ∀ g : L.Point K, localAd g r.X = r.X → localAd g v = v) :
    ∃ a b : L.lie, (∀ g : L.Point K, localAd g a = a) ∧
      ∀ z : Kˣ, localAd (F.T.τ (cocharacter d.η z))⁻¹ v = a + (z : K)^2 • b := by
  let := red.domain
  obtain ⟨hrank, hnod⟩ := root_structure K L red F d
  obtain ⟨p, hs, he⟩ := r.extend red
  have hex : d.Expansion := hs.lattice hrank.central
  have hw : d.InvolutiveLongest := (hs.longestRepresentative hrank.central).involutive
  have himp : F.Implements p.n d.w₀.toLinearMap := hs.longest hrank.central
  let fr := buildNCompatFrame p hs hnod hrank himp
  obtain ⟨_, _, heX⟩ := r.realizes he
  have hf : ∀ g : L.Point K, localAd g (p.curve (hs.support.strong p)).tangent =
      (p.curve (hs.support.strong p)).tangent → localAd g v = v := by
    rw [heX]; exact hfix
  have hspl := lem_rigid_eq_sum_zero_neg2 fr red r hs he hnod hrank hex
    hs.support.signed.positive hw himp (hs.conjugates hrank.central) hf
  have hz (z : Kˣ) : localAd (F.T.τ (cocharacter d.η z))⁻¹ (etaComponent d 0 v) =
      etaComponent d 0 v := by
    rw [component_action, neg_zero, zpow_zero, Units.val_one, one_smul]
  refine ⟨etaComponent d 0 v, etaComponent d (-2) v, weight_zero_central red r ?_ hz, ?_⟩
  · have ht := fixed_by_JX_etaComponent hs hex hw hf 0
    rwa [heX] at ht
  intro z
  conv_lhs => rw [hspl, map_add, hz, component_action]
  rw [neg_neg, zpow_two, Units.val_mul, ← sq]

/-- The nilpotent assertion of the public rigidity lemma. -/
theorem nilpotent_scales (red : L.Reductive) (r : d.CascadeParameters) {v : L.lie}
    (hfix : ∀ g : L.Point K, localAd g r.X = r.X → localAd g v = v)
    (hv : L.rsq v = 0) (z : Kˣ) :
    localAd (F.T.τ (cocharacter d.η z))⁻¹ v = (z : K)^2 • v := by
  let := red.domain
  obtain ⟨a,b,hc,he⟩ := affine_eta red r hfix
  have ha : L.rsq a = 0 := square_limit a b fun t => by
    rw [← he, localAd_sq, hv, map_zero]
  obtain ⟨hrank, _⟩ := root_structure K L red F d
  have ha0 : a = 0 := toral_rsq_eq_zero (F := F) (hrank.central a (by
    intro t
    rw [hc, character_zero, Units.val_one, one_smul])) ha
  have h1 := he 1
  have hco : cocharacter d.η (1 : Kˣ) = 1 := by funext i; simp [cocharacter]
  rw [hco, map_one, inv_one, localAd_one, ha0, zero_add, Units.val_one, one_pow, one_smul] at h1
  rw [he, ha0, zero_add, h1]

/-- Every fixed vector of weight minus two has restricted square zero,
since the restricted square is fixed of weight minus four. -/
theorem scales_nilpotent (red : L.Reductive) (r : d.CascadeParameters) {v : L.lie}
    (hfix : ∀ g : L.Point K, localAd g r.X = r.X → localAd g v = v)
    (hv : ∀ z : Kˣ, localAd (F.T.τ (cocharacter d.η z))⁻¹ v = (z : K)^2 • v) :
    L.rsq v = 0 := by
  have hf (g : L.Point K) (hg : localAd g r.X = r.X) :
      localAd g (L.rsq v) = L.rsq v := by rw [← localAd_sq, hfix g hg]
  obtain ⟨a,b,_,he⟩ := affine_eta red r hf
  apply Subtype.ext
  apply Dual.ext
  intro t
  let l := L.jetCovector t
  have hp : X^4 * C (l (L.rsq v)) = C (l a) + X^2 * C (l b) := by
    apply poly_units_ext
    intro z
    have hz := congrArg l (he z)
    rw [← localAd_sq, hv, ← L.model_rsq, L.model.squareMap_smul, L.model_rsq,
      map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul, ← pow_mul] at hz
    simp only [eval_mul, eval_X, eval_C, eval_pow, eval_add]
    exact hz
  have ht := congrArg (fun p : K[X] => p.coeff 4) hp
  change l (L.rsq v) = 0
  norm_num [coeff_mul_C, coeff_X_pow, coeff_C] at ht
  exact ht

/-- For every J_X-fixed point v in the restricted cone, the map on
regular functions induced by gX ↦ gv defines a graded equivariant
endomorphism of the derived Ext ring. The image theorem at X applies
even when v does not have dense orbit. -/
theorem endomorphism_of_fixed (red : L.Reductive) (r : d.CascadeParameters)
    (hx : L.rsq r.X = 0) {v : L.lie} (hv : L.rsq v = 0)
    (hfix : ∀ g : L.Point K, localAd g r.X = r.X → localAd g v = v) :
    ∃ ψ : L.FirstExt →ₐ[K] L.FirstExt, L.extAction.Equivariant L.extAction ψ ∧
      (∀ (q : ℕ) (b : L.FirstExt), b ∈ L.FirstExtq q → ψ b ∈ L.FirstExtq q) ∧
      ∀ b : L.FirstExt,
        (L.coneAction red.smooth).pullOrbit (coneEval r.X hx) red.extEvaluation.toAlgHom (ψ b) =
        (L.coneAction red.smooth).pullOrbit (coneEval v hv) red.extEvaluation.toAlgHom b := by
  let := red.domain
  obtain ⟨_, _, _, o⟩ := r.manuscript red
  let e := (L.coneAction red.smooth).pullOrbit (coneEval r.X hx) red.extEvaluation.toAlgHom
  let e' := (L.coneAction red.smooth).pullOrbit (coneEval v hv) red.extEvaluation.toAlgHom
  have he : Function.Injective e := o.lie.algebra_embedding
  have hr (b : L.FirstExt) : e' b ∈ e.range := by
    have hsub : (L.coneAction red.smooth).stabilizer (coneEval r.X hx) ≤
        (L.coneAction red.smooth).stabilizer (coneEval v hv) := by
      intro g hg
      exact (mem_cone_stabilizer_iff red.smooth hv g).mpr
        (hfix g ((mem_cone_stabilizer_iff red.smooth hx g).mp hg))
    obtain ⟨a,ha,ha2⟩ := (L.coneAction red.smooth).root_exists (coneEval v hv)
      red.extEvaluation.toAlgHom red.smooth b
    have hm : e' b ∈ AlgebraAction.squareSet
        (L.rightInvariants ((L.coneAction red.smooth).stabilizer (coneEval r.X hx))) :=
      ⟨a,fun g hg => ha g (hsub hg),ha2⟩
    rw [← o.lie.image] at hm
    exact hm
  let j := AlgEquiv.ofInjective e he
  let ψ := j.symm.toAlgHom.comp (e'.codRestrict e.range hr)
  have heq (b : L.FirstExt) : e (ψ b) = e' b :=
    congrArg Subtype.val (j.apply_symm_apply ((e'.codRestrict e.range hr) b))
  refine ⟨ψ,?_,?_,heq⟩
  · apply AlgebraAction.equivariant_of_points (L.separating_of_smooth red.smooth)
    intro g b
    apply he
    have h1 : e (L.extAction.act g (ψ b)) = L.regularL g (e (ψ b)) :=
      pullOrbit_ext_act red _ _ _
    have h2 : e' (L.extAction.act g b) = L.regularL g (e' b) :=
      pullOrbit_ext_act red _ _ _
    rw [h1, heq, heq, h2]
  intro q b hb
  have hdeg : d.EtaDegree q (e (ψ b)) := by
    rw [heq]
    obtain ⟨P,hP,hP'⟩ := (red.extEvaluation_degree q b).mpr hb
    change L.polyD.restrict P = (red.extEvaluation b).val at hP'
    intro g z
    dsimp only [e']
    rw [orbit_eval, orbit_eval, ← hP', coneEval_poly, coneEval_poly, localAd_mul,
      nilpotent_scales red r hfix hv z, map_smul, scale_poly (L := L) hP, pow_mul]
  have hs : e (ψ b) ∈ AlgebraAction.squareSet
      (L.rightInvariants ((L.coneAction red.smooth).stabilizer (coneEval r.X hx))) := by
    rw [← o.lie.image]
    exact ⟨ψ b,rfl⟩
  obtain ⟨c,hc,hce⟩ := (o.degree q (e (ψ b))).mpr ⟨hs,hdeg⟩
  exact (he (show e c = e (ψ b) from hce)) ▸ hc

omit [IsAlgClosed K] in
/-- Even without a good-filtration theorem, an injective differential
ensures that restriction contains the squares. -/
theorem squares_lift (redL : L.Reductive) (redG : G.Reductive) (ι : L.Hom G)
    (hinj : Function.Injective ι.tangent) (b : L.FirstExt) :
    ∃ a : G.FirstExt, ι.pullExt a = b^2 := by
  obtain ⟨u,hu⟩ := ι.tangent.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  obtain ⟨P,hP⟩ := L.polyD.restrict_surjective (redL.extEvaluation b).val
  let Q := G.model.law.pull L.model.law u P
  have hQ : ι.pullQ Q = P := by
    change L.model.law.pull G.model.law ι.tangent (G.model.law.pull L.model.law u P) = P
    rw [← AlgHom.comp_apply, L.model.law.pull_comp, hu, L.model.law.pull_id]
    rfl
  have hm : G.polyD.restrict Q ^ 2 ∈ (G.coneAction redG.smooth).firstInvariants :=
    (G.coneAction redG.smooth).squares_le (Algebra.subset_adjoin ⟨_, rfl⟩)
  obtain ⟨a,ha⟩ := redG.extEvaluation.surjective ⟨_,hm⟩
  refine ⟨a, redL.extEvaluation.injective ?_⟩
  rw [redL.extEvaluation_natural redG, ha, map_pow]
  apply Subtype.ext
  change ι.pullN (G.polyD.restrict Q ^ 2) = (redL.extEvaluation b).val ^ 2
  rw [map_pow, Hom.pullN_restrict, hQ, hP]


private theorem orbit_point (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (f : G.FirstExt →ₐ[K] L.FirstExt)
    (hf : L.extAction.Over G.extAction ι f)
    (x : L.lie) (hx : L.rsq x = 0) :
    ∃ v : G.lie, ∃ hv : G.rsq v = 0, ∀ (g : L.Point K) (a : G.FirstExt),
      g.eval ((L.coneAction redL.smooth).pullOrbit (coneEval x hx)
        redL.extEvaluation.toAlgHom (f a)) =
      coneEval (localAd (ι.point g) v) (by rw [localAd_sq, hv, map_zero])
        (redG.extEvaluation a).val := by
  let u := (((coneEval x hx).comp (L.coneAction redL.smooth).firstInvariants.val).comp
    (redL.extEvaluation.toAlgHom.comp f)).comp redG.extEvaluation.symm.toAlgHom
  let v := lieOfConePoint (extendFromConeFirst (G.coneAction redG.smooth) u)
  have he (b : G.FirstExt) : coneEval v.val v.property (redG.extEvaluation b).val =
      coneEval x hx (redL.extEvaluation (f b)).val := by
    dsimp only [v]
    rw [coneEval_lieOfConePoint, extendFromConeFirst_apply]
    simp only [u, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
      Subalgebra.coe_val]
  refine ⟨v.val, v.property, ?_⟩
  intro g a
  have action : L.extAction.act g⁻¹ (f a) = f (G.extAction.act (ι.point g)⁻¹ a) := by
    rw [← map_inv, ← AlgebraAction.act_rep, ← AlgebraAction.act_rep]
    have hdual : ι.dual (L.pointDual g⁻¹) = G.pointDual (ι.point g⁻¹) := by
      apply Dual.ext
      intro b
      exact (Hom.point_eval ι g⁻¹ b).symm
    have h := AlgebraAction.over_action.mp hf (L.pointDual g⁻¹) a
    rw [hdual] at h
    exact h
  obtain ⟨Y, hY, hrat⟩ := redL.extEvaluation_rational
  obtain ⟨Z, hZ, hrat'⟩ := redG.extEvaluation_rational
  have hL : (L.coneAction redL.smooth).act g⁻¹ (redL.extEvaluation (f a)).val =
      (redL.extEvaluation (L.extAction.act g⁻¹ (f a))).val :=
    (AlgebraAction.Equivariant.on_act hY g⁻¹ _).trans (congrArg Subtype.val (hrat.act g⁻¹ (f a)))
  have hG : (G.coneAction redG.smooth).act (ι.point g)⁻¹ (redG.extEvaluation a).val =
      (redG.extEvaluation (G.extAction.act (ι.point g)⁻¹ a)).val :=
    (AlgebraAction.Equivariant.on_act hZ (ι.point g)⁻¹ _).trans
      (congrArg Subtype.val (hrat'.act (ι.point g)⁻¹ a))
  rw [AlgebraAction.pullOrbit_apply, AlgEquiv.coe_toAlgHom, AlgebraAction.orbitAt_eval,
    coneEval_translate redG.smooth v.val v.property (ι.point g) _ rfl,
    AlgHom.comp_apply, hL, action, hG, he]

omit [IsAlgClosed K] in
private theorem cone_fixed (red : G.Reductive) {v : G.lie} (hv : G.rsq v = 0)
    {g : G.Point K}
    (he : ∀ a : G.FirstExt,
      coneEval (localAd g v) (by rw [localAd_sq, hv, map_zero]) (red.extEvaluation a).val =
      coneEval v hv (red.extEvaluation a).val) :
    localAd g v = v := by
  apply G.lieBasis.ext_elem
  intro i
  let b := G.polyD.restrict (MvPolynomial.X i)
  have hm : b^2 ∈ (G.coneAction red.smooth).firstInvariants :=
    (G.coneAction red.smooth).squares_le (Algebra.subset_adjoin ⟨_,rfl⟩)
  obtain ⟨a,ha⟩ := red.extEvaluation.surjective ⟨_,hm⟩
  have he' := he a
  rw [show (red.extEvaluation a).val = b^2 from congrArg Subtype.val ha, map_pow,
    map_pow, coneEval_poly, coneEval_poly, Restricted.atVector_X, Restricted.atVector_X] at he'
  exact frobenius_inj K 2 he'

private theorem central_fixed (red : L.Reductive) {s : L.Point K}
    (hs : ∀ g : L.Point K, s * g = g * s) (x : L.lie) :
    localAd s x = x := by
  apply Subtype.ext
  apply Dual.ext
  intro b
  rw [localAd, Hom.tangent_apply]
  apply congrArg x.val.lin
  apply L.separating_of_smooth red.smooth
  intro y
  rw [← Hom.point_eval, conjugate_at, inv_inv, hs, mul_inv_cancel_right]

/-- Automatic grading and factorization for a homomorphism satisfying the
central fixed-space criterion. Existence uses the orbit image theorem.
Uniqueness uses the square-lifting result, independently of surjectivity. -/
theorem factorization (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hinj : Function.Injective ι.tangent)
    (S : Set (L.Point K)) (hc : ∀ s ∈ S, ∀ g : L.Point K, s * g = g * s)
    (hs : ∀ v : G.lie, (∀ s ∈ S, localAd (ι.point s) v = v) →
      ∃ w : L.lie, ι.tangent w = v)
    (f : G.FirstExt →ₐ[K] L.FirstExt) (hf : L.extAction.Over G.extAction ι f) :
    (∀ (q : ℕ) (a : G.FirstExt), a ∈ G.FirstExtq q → f a ∈ L.FirstExtq q) ∧
    (∀ a : G.FirstExt, ι.pullExt a = 0 → f a = 0) ∧
    ∃! ψ : L.FirstExt →ₐ[K] L.FirstExt, L.extAction.Equivariant L.extAction ψ ∧
      (∀ (q : ℕ) (b : L.FirstExt), b ∈ L.FirstExtq q → ψ b ∈ L.FirstExtq q) ∧
      f = ψ.comp ι.pullExt := by
  let := redL.domain
  obtain ⟨_,⟨p⟩⟩ := L.scheme_pair_exists redL
  obtain ⟨d⟩ := p.has_data redL
  obtain ⟨r⟩ := d.cascadeParameters_exist redL
  obtain ⟨_, hx, _, o⟩ := r.manuscript redL
  obtain ⟨v,hv,he⟩ := orbit_point redL redG ι f hf r.X hx
  have hfix (g : L.Point K) (hg : localAd g r.X = r.X) : localAd (ι.point g) v = v := by
    apply cone_fixed redG hv
    intro a
    have h1 := he 1 a
    rw [orbit_eval, map_one] at h1
    have h1' : coneEval r.X hx (redL.extEvaluation (f a)).val =
        coneEval v hv (redG.extEvaluation a).val := by
      have hL : ∀ (u : L.lie) (hu : L.rsq u = 0), u = r.X →
          coneEval u hu (redL.extEvaluation (f a)).val =
          coneEval r.X hx (redL.extEvaluation (f a)).val := by rintro _ _ rfl; rfl
      have hR : ∀ (u : G.lie) (hu : G.rsq u = 0), u = v →
          coneEval u hu (redG.extEvaluation a).val =
          coneEval v hv (redG.extEvaluation a).val := by rintro _ _ rfl; rfl
      rw [hL _ _ (localAd_one r.X), hR _ _ (localAd_one v)] at h1
      exact h1
    rw [← he, orbit_eval]
    obtain ⟨P,hP⟩ := L.polyD.restrict_surjective (redL.extEvaluation (f a)).val
    rw [← h1', ← hP, coneEval_poly, coneEval_poly, hg]
  obtain ⟨w,hw⟩ := hs v (fun s hs' => hfix s (central_fixed redL (hc s hs') r.X))
  have hw0 : L.rsq w = 0 := by
    apply hinj
    rw [map_zero]
    exact (ι.tangent_sq w).trans (by change G.rsq (ι.tangent w) = 0; rw [hw,hv])
  have hwf (g : L.Point K) (hg : localAd g r.X = r.X) : localAd g w = w := by
    apply hinj
    rw [← ι.tangent_localAd redL.smooth, hw, hfix g hg]
  obtain ⟨ψ,hψ,hgrade,hformula⟩ := endomorphism_of_fixed redL r hx hw0 hwf
  have hcomp (a : G.FirstExt) : f a = ψ (ι.pullExt a) := by
    apply o.lie.algebra_embedding
    rw [hformula]
    apply L.separating_of_smooth redL.smooth
    intro g
    rw [he, orbit_eval, redL.extEvaluation_natural redG]
    have hN : (ι.pullNFirst redL.smooth redG.smooth (redG.extEvaluation a)).val =
        ι.pullN (redG.extEvaluation a).val := rfl
    obtain ⟨P,hP⟩ := G.polyD.restrict_surjective (redG.extEvaluation a).val
    rw [hN, ← hP, Hom.pullN_restrict, coneEval_poly, coneEval_poly]
    have hp : L.model.atVector (localAd g w) (ι.pullQ P) =
        G.model.atVector (ι.tangent (localAd g w)) P :=
      L.model.law.pull_eval G.model.law ι.tangent (localAd g w) P
    rw [hp, ← ι.tangent_localAd redL.smooth, hw]
  refine ⟨fun q a ha => by rw [hcomp]; exact hgrade q _ (ι.pullExt_degree ha),
    fun a ha => by rw [hcomp, ha, map_zero],
    ψ, ⟨hψ,hgrade,AlgHom.ext hcomp⟩, ?_⟩
  rintro ψ' ⟨_,_,heq⟩
  apply AlgHom.ext
  intro b
  obtain ⟨a,ha⟩ := squares_lift redL redG ι hinj b
  have h : ψ' b ^ 2 = ψ b ^ 2 := by
    rw [← map_pow, ← map_pow, ← ha, ← hcomp, heq, AlgHom.comp_apply]
  apply o.lie.algebra_embedding
  let := L.coordinate_char
  apply frobenius_inj A 2
  simp only [frobenius_def, ← map_pow, h]

#print axioms weight_zero_central
#print axioms affine_eta
#print axioms nilpotent_scales
#print axioms scales_nilpotent
#print axioms endomorphism_of_fixed
#print axioms squares_lift
#print axioms factorization

end
end CharTwo.AstraSprint.Grading

