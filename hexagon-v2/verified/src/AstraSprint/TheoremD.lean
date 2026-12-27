import ExtensionA204.IntegrationDischarge

/-!
# Ordinary coordinates inside the two untwisted covers

For the full involution and restricted nullcone orbits, the defect computes
the degree of the inclusions into the untwisted Tate and self-Ext rings.
These are inclusions of rational G-algebras. In defect zero they are actual
normalizations, with good filtrations for *every* flag. Comparing them
through the canonical splitting gives a criterion for regularity of E.
-/

namespace CharTwo.AstraSprint.TheoremD
noncomputable section

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.ExtensionA204.IntegrationDischarge

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}

section Row

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
  {X : G.AlgebraAction B} (e : C ≃ₐ[K] X.firstInvariants)

/-- The ordinary ring maps into the inverse twist by squaring and applying
the inverse evaluation map. There is no orbit or choice of flag in the map. -/
def ordinary : B →ₐ[K] Untwist K C :=
  let j := Untwist.extend (X.firstInvariants.val.comp e.toAlgHom)
  let hj : Function.Injective j := fun _ _ h =>
    (Untwist.of K C).symm.injective (e.injective (Subtype.ext ((Untwist.of K B).injective h)))
  (AlgEquiv.ofInjective j hj).symm.toAlgHom.comp
    ((Untwist.squash K B).codRestrict j.range (fun b =>
      let u : X.firstInvariants := ⟨b ^ 2, X.squares_le (Algebra.subset_adjoin ⟨b, rfl⟩)⟩
      ⟨Untwist.of K C (e.symm u), congrArg (fun a : X.firstInvariants =>
        Untwist.of K B a.val) (e.apply_symm_apply u)⟩))

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem ordinary_eval (b : B) :
    (e (Untwist.val (ordinary e b))).val = b ^ 2 := by
  let j := Untwist.extend (X.firstInvariants.val.comp e.toAlgHom)
  have hj : Function.Injective j := fun _ _ h =>
    (Untwist.of K C).symm.injective (e.injective (Subtype.ext ((Untwist.of K B).injective h)))
  let u : X.firstInvariants := ⟨b ^ 2, X.squares_le (Algebra.subset_adjoin ⟨b, rfl⟩)⟩
  have hb : Untwist.squash K B b ∈ j.range :=
    ⟨Untwist.of K C (e.symm u), congrArg (fun a : X.firstInvariants =>
      Untwist.of K B a.val) (e.apply_symm_apply u)⟩
  exact (Untwist.of K B).injective (congrArg Subtype.val
    ((AlgEquiv.ofInjective j hj).apply_symm_apply ⟨_, hb⟩))

theorem ordinary_equivariant (s : G.Smooth) (Y : G.AlgebraAction C)
    (hf : Representation.FactorsFrobenius Y.rep)
    (he : ∃ Z : G.AlgebraAction X.firstInvariants,
      Z.Equivariant X X.firstInvariants.val ∧ RationalIso Y Z e) :
    X.Equivariant (Y.untwist s hf) (ordinary e) := by
  obtain ⟨Z, hZ, he⟩ := he
  apply AlgebraAction.equivariant_iff.mpr
  apply (Representation.intertwines_points (G.separating_of_smooth s)
    X.rep (Y.untwist s hf).rep (ordinary e).toLinearMap).mpr
  intro g b
  rw [act_rep, act_rep, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, untwist_act]
  apply (Untwist.of K C).symm.injective
  apply e.injective
  apply Subtype.ext
  change (e (Y.act g (Untwist.val (ordinary e b)))).val =
    (e (Untwist.val (ordinary e (X.act g b)))).val
  rw [← he.act, ordinary_eval]
  have hv := AlgebraAction.Equivariant.on_act hZ g (e (Untwist.val (ordinary e b)))
  change X.act g (e (Untwist.val (ordinary e b))).val = (Z.act g _).val at hv
  rw [← hv, ordinary_eval, map_pow]

/-- The data needed to recognize the normalization inside a prescribed
rational G-algebra. The fraction test is relative to the displayed inclusion. -/
structure Normalizes (X : G.AlgebraAction B) (Y : G.AlgebraAction C)
    (i : B →ₐ[K] C) : Prop where
  domain : IsDomain B
  target : IsDomain C
  normal : IsIntegrallyClosed C
  injective : Function.Injective i
  equivariant : X.Equivariant Y i
  finite : i.toRingHom.Finite
  squares : Local.Squares i.toRingHom
  birational : ∀ r : C, ∃ a b : B, b ≠ 0 ∧ r * i b = i a

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem Normalizes.integral {Y : G.AlgebraAction C} {i : B →ₐ[K] C}
    (h : Normalizes X Y i) (r : C) : letI := i.toAlgebra; IsIntegral B r := by
  let := i.toAlgebra
  obtain ⟨a, ha⟩ := h.squares r
  apply IsIntegral.of_pow (show 0 < 2 by decide)
  rw [← ha]
  exact isIntegral_algebraMap (R := B) (x := a)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem Normalizes.surjective {Y : G.AlgebraAction C} {i : B →ₐ[K] C}
    (h : Normalizes X Y i) (hB : IsIntegrallyClosed B) : Function.Surjective i := by
  let := h.domain
  let := h.target
  let := hB
  exact Degree.surjective_of_normal i.toRingHom h.injective h.squares
    ((Degree.degree_one_iff i.toRingHom h.injective).mpr h.birational)

/-- At defect zero, the actual algebra map given by squaring in ordinary
coordinates is the normalization map on either orbit row. -/
theorem ordinary_normalizes (red : G.Reductive) (Y : G.AlgebraAction C)
    (hf : Representation.FactorsFrobenius Y.rep)
    (he : ∃ Z : G.AlgebraAction X.firstInvariants,
      Z.Equivariant X X.firstInvariants.val ∧ RationalIso Y Z e)
    {F : G.Flag} {D : ℕ} {y : B →ₐ[K] K}
    (row : X.OrbitRow y e.toAlgHom F D) (hc : row.Conclusions red 0) :
    Normalizes X (Y.untwist red.smooth hf) (ordinary e) := by
  let := red.domain
  let := red.normal
  let := row.domain
  let := row.bounds.domain
  have heq : (ordinary e).toRingHom = (Untwist.of K C).toRingHom.comp
      (row.lower red.smooth) := by
    apply RingHom.ext
    intro b
    apply (Untwist.of K C).symm.injective
    apply row.middle_injective
    exact (ordinary_eval e b).trans (row.middle_lower red.smooth b).symm
  have hdeg : Degree.degree (row.lower red.smooth) (row.lower_injective red.smooth) = 1 :=
    hc.degree.fields.2.2.1.trans (pow_zero _)
  have hbir := (Degree.degree_one_iff _ (row.lower_injective red.smooth)).mp hdeg
  have hj : Function.Injective (ordinary e).toRingHom := by
    rw [heq]
    exact (Untwist.of K C).injective.comp (row.lower_injective red.smooth)
  have hfin : (ordinary e).toRingHom.Finite := by
    rw [heq]
    exact (RingHom.Finite.of_surjective (Untwist.of K C).toRingHom
      (Untwist.of K C).surjective).comp hc.degree.finite.1
  have hoff (b : B) : ordinary e b = Untwist.of K C (row.lower red.smooth b) :=
    DFunLike.congr_fun heq b
  refine ⟨row.domain, row.bounds.domain, row.bounds.normal red.smooth, hj,
    ordinary_equivariant e red.smooth Y hf he, hfin, ?_, ?_⟩
  · intro r
    obtain ⟨a, rfl⟩ := (Untwist.of K C).surjective r
    obtain ⟨b, hb⟩ := row.lower_squares red.smooth a
    refine ⟨b, ?_⟩
    change ordinary e b = _
    rw [hoff, hb, map_pow]
  · intro r
    obtain ⟨a, rfl⟩ := (Untwist.of K C).surjective r
    obtain ⟨b, c, hc, ha⟩ := hbir a
    exact ⟨b, c, hc, by rw [hoff, hoff, ← map_mul, ha]⟩

end Row

/-- Both full orbit closures are normalized by the algebras in the
canonical splitting whenever the defect is zero at one flag. -/
theorem full_normalizations (red : G.Reductive) {F : G.Flag} {d : F.Data} (h : d.f = 0) :
    Normalizes (G.coneAction red.smooth) (G.extUntwist red.smooth)
      (ordinary red.extEvaluation) ∧
    Normalizes (G.involutionAction red.smooth) (G.tateUntwist red.smooth)
      (ordinary red.tateEvaluation) := by
  obtain ⟨r⟩ := d.cascadeParameters_exist red
  obtain ⟨_, _, o, _, hi, hn⟩ := (d.degrees red).both r (r.negative red)
  rw [h] at hi hn
  exact ⟨ordinary_normalizes red.extEvaluation red G.extAction
    ((G.extAction.frobenius_factor_iff red.smooth).mpr (G.extAction_frobenius red.smooth))
    red.extEvaluation_rational o.lie hn,
    ordinary_normalizes red.tateEvaluation red G.tateAction (G.tate_factors red.smooth)
    red.tateEvaluation_rational o.group hi⟩

/-- Theorem D (5) at defect zero, without assuming normality of the cone
or regularity of E. One flag witnesses the defect, all flags get a filtration. -/
theorem good_of_defect_zero (red : G.Reductive) {F : G.Flag} {d : F.Data} (h : d.f = 0) :
    ConeOrNormHasGoodFiltration red := by
  have H := (full_normalizations red h).1
  refine ⟨Untwist K G.FirstExt, inferInstance, H.target, inferInstance, G.extUntwist red.smooth,
    ordinary red.extEvaluation, H.injective, H.equivariant, H.birational, H.integral, ?_⟩
  intro F' d'
  obtain ⟨J, _⟩ := (d'.weights_and_degrees red).ext.good
  exact ⟨J⟩

section SinglePoint

open CharTwo.Lattice CharTwo.Extension.RootWeights
open CharTwo.Extension.Rigidity CharTwo.Extension.FixedVector
open CharTwo.Extension.FixedVectorOrbit

/-- The actual orbit of the specified K-point is dense in Spec k[N]. -/
def DenseConeOrbit (red : G.Reductive) (x : {v : G.lie // G.rsq v = 0}) : Prop :=
  Dense (Set.range fun g : G.Point K =>
    (⟨RingHom.ker (g.eval.comp ((G.coneAction red.smooth).orbitAt (coneEval x.1 x.2))),
      RingHom.ker_isPrime _⟩ : PrimeSpectrum G.Cone))

/-- The one-point test in Theorem D (3) of Hexagon v1. -/
def FixesKernelAt (red : G.Reductive) (x : {v : G.lie // G.rsq v = 0}) : Prop :=
  ∀ v : G.lie, G.model.ad x.1 v = 0 → localAd (expPoint red x).1 v = v

omit [IsAlgClosed K] in
theorem dense_of_row {F : G.Flag} {D : ℕ} {red : G.Reductive}
    {x : {v : G.lie // G.rsq v = 0}}
    (h : (G.coneAction red.smooth).OrbitRow (coneEval x.1 x.2)
      red.extEvaluation.toAlgHom F D) :
    DenseConeOrbit red x := by
  apply h.dense.mono
  rintro _ ⟨g,rfl⟩
  exact ⟨g.val, rfl⟩

omit [IsAlgClosed K] in
theorem DenseConeOrbit.hits {red : G.Reductive} {x : {v : G.lie // G.rsq v = 0}}
    (hd : DenseConeOrbit red x) [IsDomain G.Cone] {a : G.Cone} (ha : a ≠ 0) :
    ∃ g : G.Point K,
      coneEval (localAd g x.1) (by rw [localAd_sq, x.2, map_zero]) a ≠ 0 := by
  unfold DenseConeOrbit at hd
  rw [dense_iff_closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure] at hd
  have hgen : (⟨⊥, ⟨bot_ne_top, by intro x y h; exact mul_eq_zero.mp h⟩⟩ : PrimeSpectrum G.Cone) ∈
      PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal (Set.range fun g : G.Point K =>
        (⟨RingHom.ker (g.eval.comp ((G.coneAction red.smooth).orbitAt (coneEval x.1 x.2))),
          RingHom.ker_isPrime _⟩ : PrimeSpectrum G.Cone))) := by
    rw [hd]; exact Set.mem_univ _
  by_contra! hzero
  apply ha
  apply Ideal.mem_bot.mp
  apply (PrimeSpectrum.mem_zeroLocus _ _).mp hgen
  apply (PrimeSpectrum.mem_vanishingIdeal _ _).mpr
  rintro _ ⟨g,rfl⟩
  change g.eval ((G.coneAction red.smooth).orbitAt (coneEval x.1 x.2) a) = 0
  rw [AlgebraAction.orbitAt_eval]
  have hz := hzero g
  rw [coneEval_translate red.smooth x.1 x.2 g _ rfl] at hz
  exact hz

theorem FixesKernelAt.translate {red : G.Reductive} {x : {v : G.lie // G.rsq v = 0}}
    (h : FixesKernelAt red x) (g : G.Point K) :
    FixesKernelAt red ⟨localAd g x.1, by rw [localAd_sq, x.2, map_zero]⟩ := by
  intro v hv
  have hzero := congrArg (localAd g⁻¹) hv
  change localAd g⁻¹ (G.model.ad (localAd g x.1) v) = localAd g⁻¹ 0 at hzero
  rw [← AffineGroup.localAd_ad, ← localAd_mul, inv_mul_cancel, localAd_one, map_zero] at hzero
  have hfixed := congrArg (localAd g) (h _ hzero)
  rw [← localAd_mul, ← localAd_mul, ← localAd_mul, mul_inv_cancel, localAd_one] at hfixed
  rw [expPoint_equivariant]
  exact hfixed

omit [IsAlgClosed K] in
private theorem eval_injective (x y : {v : G.lie // G.rsq v = 0})
    (h : coneEval x.1 x.2 = coneEval y.1 y.2) : x = y := by
  have hv := congrArg (fun p : G.Cone →ₐ[K] K => (G.conePoints (R := K) p).val) h
  have hx : (G.conePoints (R := K) (coneEval x.1 x.2)).val = x.1.val.lin :=
    coneEval_vector x.1 x.2
  have hy : (G.conePoints (R := K) (coneEval y.1 y.2)).val = y.1.val.lin :=
    coneEval_vector y.1 y.2
  exact Subtype.ext (Subtype.ext (Dual.ext (LinearMap.congr_fun (hx.symm.trans (hv.trans hy)))))

/-- Match the two Borel cells on K-points using the Frobenius pullback of E.
This uses neither regularity of E nor a classification of the group. -/
private theorem meet_cells {F : G.Flag} {D : ℕ} {red : G.Reductive}
    {n : G.Point K} {hn : n ^ 2 = 1} {X : G.lie} {hX : G.rsq X = 0}
    (hI : (G.involutionAction red.smooth).OrbitRow (involutionEval n hn)
      red.tateEvaluation.toAlgHom F D)
    (hN : (G.coneAction red.smooth).OrbitRow (coneEval X hX)
      red.extEvaluation.toAlgHom F D)
    {x : {v : G.lie // G.rsq v = 0}} (hd : DenseConeOrbit red x) :
    ∃ (g b c : G.Point K), b ∈ F.plus ∧ c ∈ F.plus ∧ localAd g x.1 = localAd b X ∧
      g * (expPoint red x).1 * g⁻¹ = c * n * c⁻¹ := by
  let := hI.domain
  let := hN.domain
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨tI, htI, hcellI⟩ := borel_orbit_open_of_detects hI.detects
  obtain ⟨tN, htN, hcellN⟩ := borel_orbit_open_of_detects hN.detects
  have ht : frobExpRingHom red tI ≠ 0 := by
    intro hz
    have h4 := frobPsiRingHom_comp_frobExpRingHom red tI
    rw [hz, map_zero] at h4
    exact pow_ne_zero 4 htI h4.symm
  obtain ⟨g, hg⟩ := hd.hits (mul_ne_zero htN ht)
  let z : {v : G.lie // G.rsq v = 0} := ⟨localAd g x.1, by rw [localAd_sq, x.2, map_zero]⟩
  change coneEval z.1 z.2 (tN * frobExpRingHom red tI) ≠ 0 at hg
  rw [map_mul, frobExpRingHom_eval] at hg
  obtain ⟨b, hb, hbe⟩ := hcellN _ (left_ne_zero_of_mul hg)
  have hi : involutionEval (expPoint red z).1 (expPoint red z).2 tI ≠ 0 :=
    fun heq => right_ne_zero_of_mul hg (by rw [heq, sq, zero_mul])
  obtain ⟨c, hc, hce⟩ := hcellI _ hi
  refine ⟨g, b, c, hb, hc, ?_, ?_⟩
  · have hbx : G.rsq (localAd b X) = 0 := by rw [localAd_sq, hX, map_zero]
    apply congrArg Subtype.val (eval_injective z ⟨localAd b X, hbx⟩ ?_)
    rw [hbe, coneEval_translate red.smooth X hX b hbx rfl]
    exact AlgHom.ext fun a => AlgebraAction.orbitAt_eval _ _ b a
  · have hbase : base K n = n := Point.ext (AlgHom.ext fun _ => Algebra.algebraMap_self_apply _)
    have heq := involution_orbit_test n hn red.smooth c
    rw [← hce, hbase] at heq
    exact (expPoint_equivariant red g x).symm.trans (Point.ext heq)

private theorem preserve_unipotent (red : G.Reductive) {F : G.Flag} (d : F.Data)
    {b : G.Point K} (hb : b ∈ F.plus) {v : G.lie} (hv : v ∈ Highest.unipotentLie F d) :
    localAd b v ∈ Highest.unipotentLie F d := by
  apply Highest.subgroupLie_localAd_mem _ hv
  intro u hu
  have hrad := (d.radicals red).1
  change u ∈ (F.T.rising d.twiceRho : Set (G.Point K)) at hu
  rw [← hrad] at hu
  change b * u * b⁻¹ ∈ (F.T.rising d.twiceRho : Set (G.Point K))
  rw [← hrad]
  have h1 := unipotents_conj (B := F.plus) (C := F.plus) (t := b⁻¹) hu
      (by rw [inv_inv]; exact F.plus.mul_mem (F.plus.mul_mem hb hu.1) (F.plus.inv_mem hb))
  rwa [inv_inv] at h1

private theorem fixed_unipotent_zero (red : G.Reductive) {F : G.Flag} {d : F.Data}
    {p : d.RootGroups} (hs : p.RootSpaces)
    (himp : F.Implements p.n d.w₀.toLinearMap) (ho : d.Opposes)
    {v : G.lie} (hv : v ∈ Highest.unipotentLie F d) (hfix : localAd p.n v = v) :
    v = 0 := by
  rw [Highest.unipotentLie_eq_span red F d hs] at hv
  rw [← d.adSplit.sum_proj v]
  refine Finset.sum_eq_zero fun μ _ => ?_
  change d.weightProj μ v = 0
  by_cases hμ : μ ∈ d.roots
  · rw [← hfix]
    refine Submodule.span_induction ?_ (by rw [map_zero,map_zero])
      (fun x y _ _ hx hy => by rw [map_add,map_add,hx,hy,add_zero])
      (fun c x _ hx => by rw [map_smul,map_smul,hx,smul_zero]) hv
    rintro _ ⟨α,rfl⟩
    exact d.weightProj_other (fun heq => hs.support.signed.asymmetric hμ
      (heq.symm ▸ ho α.val α.property)) (himp.adjoint (p.root α.val α.property).plus.vector_weight)
  · refine Submodule.span_induction ?_ (map_zero _)
      (fun x y _ _ hx hy => by rw [map_add,hx,hy,add_zero])
      (fun c x _ hx => by rw [map_smul,hx,smul_zero]) hv
    rintro _ ⟨α,rfl⟩
    exact d.weightProj_other (fun heq => hμ (heq.symm ▸ α.property))
      (p.root α.val α.property).plus.vector_weight

/-- Necessity in the single-point test of Hexagon v1, Theorem D (3).
There is no condition on other points or on other parameters of the line. -/
theorem single_point_implies_independence (red : G.Reductive)
    {x : {v : G.lie // G.rsq v = 0}}
    (hd : DenseConeOrbit red x) (hfix : FixesKernelAt red x) :
    CascadeCorootsMod2Indep red := by
  intro F d
  let := red.domain
  obtain ⟨hrank, hnod⟩ := root_structure K G red F d
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨p, hs, he⟩ := rc.extend red
  let E : ↥d.cascade → G.lie := fun i => (p.member i).minus.vector
  have hE : d.NegativeVectors E := fun i =>
    ⟨(p.member i).minus_vector hs.support hnod (d.recursion.subset i.property),
      (p.member i).minus.vector_weight⟩
  have hpn : rc.n = p.n := by
    change (d.order.map fun i => (rc.root i).n).prod = (d.order.map fun i => (p.member i).n).prod
    congr 1; exact List.map_congr_left fun i _ => congrArg Root.n (he i).symm
  obtain ⟨_, _, o, _⟩ := (d.degrees red).both rc hE
  obtain ⟨g, b, c, hb, hc, hX, hy⟩ := meet_cells o.group o.lie hd
  have hdisj : ∀ v : G.lie, G.model.ad (∑ i, E i) v = 0 →
      v ∈ Highest.unipotentLie F d → v = 0 := by
    intro v had hv
    have hfix' := hfix.translate g (localAd b v) (by
      change G.model.ad (localAd g x.1) (localAd b v) = 0
      rw [hX, AffineGroup.localAd_ad, had, map_zero])
    rw [expPoint_equivariant, hy, hpn] at hfix'
    let u := c⁻¹ * b
    have hu := F.plus.mul_mem (F.plus.inv_mem hc) hb
    have hfu : localAd p.n (localAd u v) = localAd u v := by
      have h := congrArg (localAd c⁻¹) hfix'
      rw [← localAd_mul, ← localAd_mul, ← localAd_mul] at h
      rw [← localAd_mul]
      have heq : c⁻¹ * (c * p.n * c⁻¹) * b = p.n * u := by dsimp [u]; group
      rwa [heq] at h
    have hz := fixed_unipotent_zero red hs (hs.longest hrank.central)
      (hs.opposition hrank.central) (preserve_unipotent red d hu hv) hfu
    have h := congrArg (localAd u⁻¹) hz
    change localAd u⁻¹ (localAd u v) = localAd u⁻¹ 0 at h
    rwa [← localAd_mul, inv_mul_cancel, localAd_one, map_zero] at h
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  let aK : d.cascade → K := fun j => zmod2Cast K (a j)
  have hz : p.orbitPlus aK = 0 := by
    apply hdisj
    · change G.model.ad (∑ j : d.cascade, (p.member j).minus.vector) _ = 0
      rw [← p.orbitSum_eq]
      have ht : p.orbitSum = (p.curve (hs.support.strong p)).tangent := p.tangent_sum _
      rw [ht]
      exact cascade_coroot_kernel_vector hs a ha
    · rw [Highest.unipotentLie_eq_span red F d hs, RootGroups.orbitPlus,
        Fintype.linearCombination_apply]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨j.val, d.recursion.subset j.property⟩, rfl⟩
  have hu : p.orbitBlockFrame (aK, 0, 0) = 0 := by
    rw [p.orbitBlockFrame_apply]
    simp only [hz,map_zero,add_zero]
  have heq := p.orbitBlockFrame_injective hs (hu.trans (map_zero _).symm)
  have hai : aK i = 0 := congrArg (fun z : d.OrbitBlock => z.1 i) heq
  exact (zmod2Cast K).injective (hai.trans (map_zero _).symm)

end SinglePoint

section HeightBound

open CharTwo.Lattice CharTwo.Extension.RootWeights
open CharTwo.Extension.WeylInvolutions
open CharTwo.Extension

variable {F : G.Flag} {d : F.Data}

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] in
private theorem no_fixed_root (hs : d.Signed) (he : d.Expansion)
    {a : F.P} (ha : a ∈ d.signedRoots) (h : d.w₀ a = a) : False := by
  rcases (d.mem_signedRoots a).mp ha with hp | hn
  · exact hs.asymmetric hp (by simpa only [h] using hs.opposes he a hp)
  · exact hs.asymmetric hn (by simpa only [map_neg,h] using hs.opposes he (-a) hn)

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem nonnegated_degree_bound (hs : d.Signed) (hd : d.NoDouble)
    (he : d.Expansion) (hw : d.InvolutiveLongest) {a : F.P}
    (ha : a ∈ d.signedRoots) (hn : d.w₀ a ≠ -a) : |d.degree a| ≤ 2 := by
  have w := WeylInvolution.of_w₀ hs he hw
  have hwa := w.signed_mem ha
  have hne : d.w₀ a ≠ a := no_fixed_root hs he ha
  have hpair := pair_mul_pair_bounds hs hd hwa ha hne hn
  have hsym := w.pair_coroot hs ha (d.w₀ a)
  rw [hw a] at hsym
  rw [hsym] at hpair
  have hge : 0 ≤ Lattice.pair (d.w₀ a) (WeylInvolutions.signedCoroot d a) := by
    by_contra! hneg
    have hmin : -2 < Lattice.pair (d.w₀ a) (WeylInvolutions.signedCoroot d a) := by
      nlinarith [hpair.2]
    have ho : Lattice.pair (d.w₀ a) (WeylInvolutions.signedCoroot d a) = -1 := by omega
    have hr := signedReflection_mem_signedRoots hs ha hwa
    rw [signedReflection_apply, ho, neg_one_smul, sub_neg_eq_add] at hr
    exact no_fixed_root hs he hr (by rw [map_add, hw a, add_comm])
  have hsum := congrArg (fun x => Lattice.pair x (WeylInvolutions.signedCoroot d a)) (he a)
  rw [sub_pair, pair_signedCoroot_self hs ha, sum_pair] at hsum
  rw [d.degree_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := 2 - Lattice.pair (d.w₀ a) (WeylInvolutions.signedCoroot d a))
    ?_ (by omega)
  rw [hsum]
  refine Finset.sum_le_sum fun b hb => ?_
  rw [smul_pair]
  exact pair_abs_le_prod d ha (d.recursion.subset hb)

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Independence rules out the entire quadratic correction set. Equality
in the absolute pairing bound forces each nonzero reverse pairing to be -1,
so each incident cascade root is at most as long as this root. -/
theorem no_quadratic_correction (hs : d.Signed) (he : d.Expansion)
    (hw : d.InvolutiveLongest)
    (hi : LinearIndependent (ZMod 2) (fun β : d.cascade => OrbitLattice.reduce (d.coroot β.val))) :
    weightNeg4 d = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro a ha
  apply coroot_indep_no_long_weightNeg4 hs he hw hi ha
  intro b hb hne
  have hpos := d.metric_pos ((d.positive b).mp (d.recursion.subset hb)).1
  have hp := (weightNeg4_pair_nonpos d he ha).1 b hb
  have hrev := (weightNeg4_pair_nonpos d he ha).2 b hb hne
  have h₁ := d.metric_pair (d.recursion.subset hb) a
  have h₂ := signedCoroot_metric_pair d ((mem_weightNeg4 d).mp ha).1 b
  rw [hrev, d.metric_symm b a] at h₂
  have hm : Lattice.pair a (d.coroot b) ≤ -1 := by omega
  nlinarith

/-- Classification-free bound on every root for the actual cascade grading.
It applies to non-negated roots as well as to the moving Levi. -/
theorem eta_root_bound (red : G.Reductive) (hs : d.Signed) (hd : d.NoDouble)
    (he : d.Expansion) (hw : d.InvolutiveLongest)
    (hi : LinearIndependent (ZMod 2) (fun β : d.cascade => OrbitLattice.reduce (d.coroot β.val)))
    {a : F.P} (ha : a ∈ d.signedRoots) : -2 ≤ d.degree a ∧ d.degree a ≤ 2 := by
  by_cases hn : d.w₀ a = -a
  · have ha' := (RootWeights.mem_negatedRoots d).mpr ⟨ha, hn⟩
    have hb := negatedRoots_degree_bounds d he ha'
    obtain ⟨k, hk⟩ := negatedRoots_degree_even d red ha'
    have h4 : d.degree a ≠ -4 := by
      intro h
      have hmem := (mem_weightNeg4 d).mpr ⟨ha, hn, h⟩
      rw [no_quadratic_correction hs he hw hi] at hmem
      exact Finset.notMem_empty _ hmem
    have h4' : d.degree a ≠ 4 := by
      intro h
      have hmem : -a ∈ weightNeg4 d := (mem_weightNeg4 d).mpr
        ⟨by rw [← hn]; exact (WeylInvolution.of_w₀ hs he hw).signed_mem ha,
          by rw [map_neg, hn], by rw [Data.degree, neg_pair]; change -d.degree a = -4; rw [h]⟩
      rw [no_quadratic_correction hs he hw hi] at hmem
      exact Finset.notMem_empty _ hmem
    omega
  · exact abs_le.mp (nonnegated_degree_bound hs hd he hw ha hn)

end HeightBound

section Kernel

open CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVector
open CharTwo.Lattice Module

/- Refine the rank computation by identifying the kernel. A square-zero
operator with a stable block and an independent half-frame outside that
block has no other kernel vectors. -/
omit [CharP K 2] [IsAlgClosed K] in
private theorem kernel_frame {V C W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup C] [Module K C] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K C] [FiniteDimensional K W]
    (D : V →ₗ[K] V) (M : C →ₗ[K] V) (P : W →ₗ[K] V)
    (sq : ∀ v, D (D v) = 0) (dims : finrank K V = finrank K C + 2 * finrank K W)
    (inj : Function.Injective M) (stable : ∀ c, D (M c) ∈ M.range)
    (orth : ∀ w c, D (P w) = M c → w = 0) :
    D.ker = (D.comp P).range ⊔ (M.domRestrict (D.comp M).ker).range := by
  have hr := (OrbitRank.frame D ⊤ M P sq dims inj stable orth
    (fun _ => Submodule.mem_top) (fun c => ⟨M c, Submodule.mem_top, rfl⟩)).rank
  have idp : Function.Injective (D.comp P) :=
    (injective_iff_map_eq_zero _).mpr fun w h => orth w 0 (h.trans (map_zero M).symm)
  let U := M.domRestrict (D.comp M).ker
  have iu : Function.Injective U := fun _ _ h => Subtype.ext (inj h)
  have dp : Disjoint (D.comp P).range U.range := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨w,rfl⟩ ⟨c,hc⟩
    rw [orth w c.val hc.symm,map_zero]
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · refine sup_le ?_ ?_
    · rintro _ ⟨w,rfl⟩
      exact LinearMap.mem_ker.mpr (sq (P w))
    · rintro _ ⟨c,rfl⟩
      exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp c.property)
  · rw [OrbitRank.sup_disjoint dp, LinearMap.finrank_range_of_inj idp,
      LinearMap.finrank_range_of_inj iu]
    have hm := (D.comp M).finrank_range_add_finrank_ker
    have hD := D.finrank_range_add_finrank_ker
    omega

variable {F : G.Flag} {d : F.Data} {p : d.RootGroups}

/-- Span of the nonpositive eta-weight spaces in the adjoint module. -/
def nonpositive (d : F.Data) : Submodule K G.lie :=
  Submodule.span K {v | ∃ a : F.P, F.T.Weight a v ∧ d.degree a ≤ 0}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem psi_injective (L : Type) [Field L] [CharP L 2]
    (hi : LinearIndependent (ZMod 2) (fun β : d.cascade => OrbitLattice.reduce (d.coroot β.val))) :
    Function.Injective (d.orbitPsi L) := by
  have hk := (coroot_indep_iff_orbitPsi_ker_bot d).mp hi
  have h₁ := (d.orbitPsi L).finrank_range_add_finrank_ker
  have h₂ := (d.orbitPsi (ZMod 2)).finrank_range_add_finrank_ker
  rw [hk, finrank_bot, add_zero, finrank_pi] at h₂
  rw [d.orbitPsi_rank L, h₂, finrank_pi] at h₁
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] in
private theorem weight_bound (hs : d.RootSupport)
    (hb : ∀ a ∈ d.signedRoots, -2 ≤ d.degree a ∧ d.degree a ≤ 2)
    {a : F.P} {v : G.lie} (hv : F.T.Weight a v) (hn : v ≠ 0) :
    -2 ≤ d.degree a ∧ d.degree a ≤ 2 := by
  by_cases ha : a = 0
  · rw [ha,d.degree_zero]; omega
  exact hb a ((d.mem_signedRoots _).mpr (hs a ha v hn hv))

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem minus_degree (he : d.Expansion) (hw : d.InvolutiveLongest)
    (i : d.cascade) : d.degree (-i.val) = -2 := by
  rw [Data.degree, neg_pair]
  exact congrArg Neg.neg (he.degree_root hw _ i.property)

/-- Independence excludes every positive eta-weight from the full Lie
centralizer of X. Unlike the fixed-space result this concerns ker(ad X). -/
theorem kernel_nonpositive (red : G.Reductive) (hs : p.RootSpaces)
    (hr : d.RootRank) (hd : d.NoDouble) (he : d.Expansion) (hw : d.InvolutiveLongest)
    (hi : LinearIndependent (ZMod 2) (fun β : d.cascade => OrbitLattice.reduce (d.coroot β.val))) :
    LinearMap.ker (G.model.ad p.orbitSum) ≤ nonpositive d := by
  let := G.finite_lie
  have hb := fun a ha => eta_root_bound red hs.support.signed hd he hw hi (a := a) ha
  have hx : G.rsq p.orbitSum = 0 := by
    rw [RootGroups.orbitSum, p.tangent_sum (hs.support.strong p)]
    exact (p.curve _).tangent_rsq
  have hm : finrank K G.lie = finrank K d.OrbitBlock + 2 * finrank K (d.offCascade → K) := by
    have hc : d.cascade.card ≤ d.N := Finset.card_le_card d.recursion.subset
    rw [hr.dimension, d.orbitBlock_dim, finrank_pi, Fintype.card_coe, d.offCascade_card]
    omega
  rw [kernel_frame (G.model.ad p.orbitSum) p.orbitBlockFrame d.offSource
    (G.model.ad_sq p.orbitSum (G.model_zero _ hx)) hm (p.orbitBlockFrame_injective hs)
    (fun z => ⟨_,(p.orbitSum_block hs d.cascadeArrows z).symm⟩)
    (p.orbitBlockFrame_orthogonal hs)]
  refine sup_le ?_ ?_
  · rintro _ ⟨w,rfl⟩
    rw [LinearMap.comp_apply, G.model.ad_symm, p.orbitSum_eq, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [G.model.ad_symm, ← d.adSplit.sum_proj (d.offSource w), map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    by_cases hz : d.adSplit.proj a (d.offSource w) = 0
    · rw [hz, map_zero]; exact Submodule.zero_mem _
    have hv := d.adEig.mp (d.adSplit.weight_proj a (d.offSource w))
    refine Submodule.subset_span ⟨_, (p.member i).minus.vector_weight.ad hv, ?_⟩
    rw [d.degree_add, minus_degree he hw]
    have := (weight_bound hs.support hb hv hz).2
    omega
  · rintro _ ⟨z,rfl⟩
    have hzero : G.model.ad p.orbitSum (p.orbitBlockFrame z.val) = 0 := z.property
    rw [p.orbitSum_block hs d.cascadeArrows] at hzero
    have hvec := p.orbitBlockFrame_injective hs (hzero.trans (map_zero _).symm)
    have hz : z.val.1 = 0 := psi_injective K hi
      ((congrArg (fun z : d.OrbitBlock => z.2.1) hvec).trans (map_zero _).symm)
    change p.orbitBlockFrame z.val ∈ nonpositive d
    rw [p.orbitBlockFrame_apply, hz, map_zero, zero_add]
    apply Submodule.add_mem
    · exact Submodule.subset_span ⟨0, F.T.tangent_weight_zero (F.T.orbitAxes_mem _),
        d.degree_zero.le⟩
    rw [RootGroups.orbitMinus, Fintype.linearCombination_apply]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨_, (p.member i).minus.vector_weight,
      (minus_degree he hw i).le.trans (by decide)⟩

/-- On nonpositive weights all quadratic and higher divided powers vanish;
the action of the entire cascade product is identity plus the bracket. -/
theorem lower_product_on_nonpositive (red : G.Reductive) (hs : p.RootSpaces)
    (hd : d.NoDouble) (he : d.Expansion) (hw : d.InvolutiveLongest)
    (hi : LinearIndependent (ZMod 2) (fun β : d.cascade => OrbitLattice.reduce (d.coroot β.val)))
    {v : G.lie} (hv : v ∈ nonpositive d) :
    localAd (p.lowerProduct 1) v = v + G.model.ad p.orbitSum v := by
  have hb := fun a ha => eta_root_bound red hs.support.signed hd he hw hi (a := a) ha
  refine Submodule.span_induction ?_ (by rw [map_zero, map_zero, zero_add])
    (fun x y _ _ hx hy => by rw [map_add, hx, hy, map_add]; abel)
    (fun c x _ hx => by rw [map_smul, hx, smul_add, map_smul]) hv
  rintro x ⟨a, hwt, hdeg⟩
  have trunc (i : d.cascade) {b : F.P} {w : G.lie} (h : F.T.Weight b w) {n : ℕ}
      (hneg : d.degree b - 2 * n < -2) : (p.member i).minus.term w n = 0 := by
    by_contra hne
    have hh := (weight_bound hs.support hb ((p.member i).minus.term_weight h n) hne).1
    rw [d.degree_add] at hh
    have heq : d.degree ((n : ℤ) • -i.val) = (n : ℤ) * d.degree (-i.val) := smul_pair _ _ _
    rw [heq, minus_degree he hw] at hh
    omega
  have hact (i : d.cascade) : localAd ((p.member i).minus.u 1) x =
      x + G.model.ad x (p.member i).minus.vector := by
    rw [parameter_expansion_exact (p.member i).minus x 1
        (fun _ hn => trunc i hwt (by omega)) 1,
      Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_smul, pow_one, one_smul,
      Parameter.term_zero, Parameter.term_one]
  have hcross (i j : d.cascade) :
      localAd ((p.member i).minus.u 1) (G.model.ad x (p.member j).minus.vector) =
        G.model.ad x (p.member j).minus.vector := by
    apply (p.member i).minus.fixed_of_terms
    intro n hn
    apply trunc i (hwt.ad (p.member j).minus.vector_weight)
    rw [d.degree_add, minus_degree he hw]
    omega
  have hl (l : List d.cascade) (hn : l.Nodup) :
      localAd (l.map fun i => (p.member i).minus.u 1).prod x =
        x + ∑ i ∈ l.toFinset, G.model.ad x (p.member i).minus.vector := by
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨hni, hnl⟩ := List.nodup_cons.mp hn
      rw [List.map_cons, List.prod_cons, localAd_mul, ih hnl, map_add, hact, map_sum,
        List.toFinset_cons, Finset.sum_insert (by simpa using hni), add_assoc]
      simp only [hcross]
  rw [RootGroups.lowerProduct, hl d.order (d.ordered_nodup d.ordered),
    d.order_finset, Finset.attach_eq_univ, G.model.ad_symm p.orbitSum, p.orbitSum_eq, map_sum]

end Kernel

section Equivalence

open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVector

/-- At a single flag with independent coroots, the corrected cascade point
acts trivially on the whole Lie centralizer. -/
private theorem cascade_test (red : G.Reductive) {F : G.Flag} {d : F.Data}
    (hi : LinearIndependent (ZMod 2) (fun β : d.cascade => OrbitLattice.reduce (d.coroot β.val))) :
    ∃ (n : G.Point K) (hn : n^2 = 1) (x : {v : G.lie // G.rsq v = 0}),
      d.OrbitOnExt red n hn x.1 x.2 ∧ d.OrbitRanks red.smooth n hn x.1 x.2 ∧
      FixesKernelAt red x := by
  let := red.domain
  obtain ⟨hr, hd⟩ := root_structure K G red F d
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨p, hs, hp⟩ := rc.extend red
  let E : ↥d.cascade → G.lie := fun i => (p.member i).minus.vector
  have hE : d.NegativeVectors E := fun i =>
    ⟨(p.member i).minus_vector hs.support hd (d.recursion.subset i.property),
      (p.member i).minus.vector_weight⟩
  obtain ⟨hn, hx, o, r, _, _⟩ := (d.degrees red).both rc hE
  refine ⟨rc.n, hn, ⟨∑ i, E i, hx⟩, o, r, ?_⟩
  have htest : FixesKernelAt red
      ⟨p.orbitSum, by rw [p.orbitSum_eq]; exact hx⟩ := by
    have he := hs.lattice hr.central
    have hw := (hs.longestRepresentative hr.central).involutive
    have hpos := hs.support.signed.positive
    have himp := hs.longest hr.central
    let fr := buildNCompatFrame p hs hd hr himp
    have hzero : neg4List d = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j _
      exact (Finset.eq_empty_iff_forall_notMem.mp
        (no_quadratic_correction hs.support.signed he hw hi)) j.val j.property
    have heval : (expPoint red ⟨p.orbitSum, by rw [p.orbitSum_eq]; exact hx⟩).1 =
        p.lowerProduct 1 := by
      have hh := expPoint_X_eq_yStar fr red rc hs hp hd hr he hpos hw himp (hs.conjugates hr.central)
      have ht : p.orbitSum = (p.curve (hs.support.strong p)).tangent := p.tangent_sum _
      have hsx : (⟨p.orbitSum, by rw [p.orbitSum_eq]; exact hx⟩ :
          {v : G.lie // G.rsq v = 0}) =
          ⟨(p.curve (hs.support.strong p)).tangent, (p.curve _).tangent_rsq⟩ := Subtype.ext ht
      rw [hsx, hh, yStar, correctedPoint, correctionProduct, hzero, List.map_nil,
        List.prod_nil, mul_one, fr.toRootGroups_lowerProduct hs hd hr he hw]
    intro v hv
    change G.model.ad p.orbitSum v = 0 at hv
    rw [heval, lower_product_on_nonpositive red hs hd he hw hi
        (kernel_nonpositive red hs hr hd he hw hi (LinearMap.mem_ker.mpr hv)), hv, add_zero]
  have heq : (⟨∑ i, E i, hx⟩ : {v : G.lie // G.rsq v = 0}) =
      ⟨p.orbitSum, by rw [p.orbitSum_eq]; exact hx⟩ := Subtype.ext p.orbitSum_eq.symm
  rwa [heq]

/-- One flag and one dense orbit point suffice. No Dynkin classification
or matrix realization is needed in either direction. -/
theorem single_point_iff_at_flag (red : G.Reductive)
    {x : {v : G.lie // G.rsq v = 0}} (hd : DenseConeOrbit red x)
    {F : G.Flag} (d : F.Data) :
    FixesKernelAt red x ↔ LinearIndependent (ZMod 2)
      (fun β : d.cascade => OrbitLattice.reduce (d.coroot β.val)) := by
  refine ⟨fun h => single_point_implies_independence red hd h F d, fun hi => ?_⟩
  obtain ⟨_, _, z, o, _, hz⟩ := cascade_test red hi
  obtain ⟨g,b,_,_,_,hX,_⟩ := meet_cells o.group o.lie hd
  have heq : (⟨localAd (g⁻¹ * b) z.1, by rw [localAd_sq, z.2, map_zero]⟩ :
      {v : G.lie // G.rsq v = 0}) = x := by
    apply Subtype.ext
    change localAd (g⁻¹ * b) z.1 = x.1
    rw [localAd_mul, ← hX, ← localAd_mul, inv_mul_cancel, localAd_one]
  exact heq ▸ hz.translate (g⁻¹ * b)

theorem single_point_iff (red : G.Reductive) {x : {v : G.lie // G.rsq v = 0}}
    (hd : DenseConeOrbit red x) :
    FixesKernelAt red x ↔ CascadeCorootsMod2Indep red := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  exact ⟨single_point_implies_independence red hd,
    fun hi => (single_point_iff_at_flag red hd d).mpr (hi F d)⟩

theorem exists_dense_test_iff (red : G.Reductive) :
    (∃ x, DenseConeOrbit red x ∧ FixesKernelAt red x) ↔ CascadeCorootsMod2Indep red := by
  constructor
  · rintro ⟨_,hd,h⟩
    exact single_point_implies_independence red hd h
  · intro hi
    obtain ⟨F⟩ := flag_existence K G red
    obtain ⟨d⟩ := F.data_exists red
    obtain ⟨_,_,x,o,_,h⟩ := cascade_test red (hi F d)
    exact ⟨x, dense_of_row o.lie, h⟩

end Equivalence


section Joint

variable {B C E : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
  [CommRing E] [Algebra K E]
  (X : G.AlgebraAction B) (x : B →ₐ[K] K) (Y : G.AlgebraAction C) (y : C →ₐ[K] K)

/-- Coordinate algebra of the closure of the simultaneous orbit in the
product, embedded in the group algebra by orbit pullback. -/
def joint : Subalgebra K A :=
  Algebra.adjoin K (Set.range (X.orbitAt x) ∪ Set.range (Y.orbitAt y))

def jointLeft : B →ₐ[K] joint X x Y y :=
  (X.orbitAt x).codRestrict _ fun b => Algebra.subset_adjoin (Or.inl ⟨b,rfl⟩)

def jointRight : C →ₐ[K] joint X x Y y :=
  (Y.orbitAt y).codRestrict _ fun c => Algebra.subset_adjoin (Or.inr ⟨c,rfl⟩)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem joint_fixed (he : X.stabilizer x = Y.stabilizer y) :
    joint X x Y y ≤ G.rightInvariants (X.stabilizer x) := by
  apply Algebra.adjoin_le
  rintro _ (⟨b,rfl⟩ | ⟨c,rfl⟩)
  · exact X.orbitAt_invariant x b
  · rw [he]; exact Y.orbitAt_invariant y c

private theorem joint_action (s : G.Smooth) :
    ∃ Z : G.AlgebraAction (joint X x Y y),
      Z.Equivariant G.leftRegular (joint X x Y y).val ∧
      Z.orbitAt (G.ε.comp (joint X x Y y).val) = (joint X x Y y).val := by
  have hd := G.separating_of_smooth s
  have hs : Symbol.Weights.Stable G.leftRegular.rep.onPoints (joint X x Y y).toSubmodule := by
    intro g a ha
    rw [act_rep]
    have hle : joint X x Y y ≤ (joint X x Y y).comap (G.leftRegular.act g) := by
      apply Algebra.adjoin_le
      rintro _ (⟨b,rfl⟩ | ⟨c,rfl⟩)
      · change G.leftRegular.act g (X.orbitAt x b) ∈ joint X x Y y
        rw [← act_rep,G.leftRegular_points,← X.orbitAt_act]
        exact (jointLeft X x Y y (X.act g b)).property
      · change G.leftRegular.act g (Y.orbitAt y c) ∈ joint X x Y y
        rw [← act_rep,G.leftRegular_points,← Y.orbitAt_act]
        exact (jointRight X x Y y (Y.act g c)).property
    exact hle ha
  have hex : ∃ Z : G.AlgebraAction (joint X x Y y),
      Z.Equivariant G.leftRegular (joint X x Y y).val := by
    apply exists_of_injective G.leftRegular _ Subtype.val_injective
    intro u a
    exact ⟨⟨_, Representation.stable_of_points hd _ _ hs a.property u⟩,rfl⟩
  obtain ⟨Z,hZ⟩ := hex
  refine ⟨Z,hZ,?_⟩
  have he := hZ (1 : G.Point A).eval G.generic⁻¹
  rw [G.leftRegular_point,inv_inv,mul_one] at he
  exact he.symm

variable {X x Y y}

private theorem orbit_leg_equivariant (s : G.Smooth)
    {J : Subalgebra K A} {Z : G.AlgebraAction J} (hZ : Z.Equivariant G.leftRegular J.val)
    {i : B →ₐ[K] J} (hi : ∀ b, (i b).val = X.orbitAt x b) : X.Equivariant Z i := by
  apply equivariant_iff.mpr
  apply (Representation.intertwines_points (G.separating_of_smooth s) X.rep Z.rep
    i.toLinearMap).mpr
  intro g b
  rw [act_rep,act_rep,AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply]
  apply Subtype.ext
  rw [← show G.leftRegular.act g (i b).val = (Z.act g (i b)).val from
    Equivariant.on_act hZ g (i b), hi, hi, X.orbitAt_act, ← act_rep, G.leftRegular_points]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem joint_kernel {Z : G.AlgebraAction (joint X x Y y)}
    {z : joint X x Y y →ₐ[K] K} (hZ : Z.orbitAt z = (joint X x Y y).val)
    (hker : (X.orbitDifferential x).ker ≤ (Y.orbitDifferential y).ker) :
    (Z.orbitDifferential z).ker = (X.orbitDifferential x).ker := by
  apply le_antisymm
  · intro v hv
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro b
    have he := LinearMap.congr_fun (LinearMap.mem_ker.mp hv) (jointLeft X x Y y b)
    rw [Z.orbitDifferential_inverse,hZ] at he
    rw [X.orbitDifferential_inverse]
    exact he
  intro v hv
  have hy := hker hv
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  rintro ⟨a,ha⟩
  rw [Z.orbitDifferential_inverse,hZ]
  change v.val.lin (G.σ a) = 0
  change a ∈ Algebra.adjoin K _ at ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with ⟨b,rfl⟩ | ⟨c,rfl⟩
    · rw [← X.orbitDifferential_inverse,LinearMap.mem_ker.mp hv]; rfl
    · rw [← Y.orbitDifferential_inverse,LinearMap.mem_ker.mp hy]; rfl
  | algebraMap k =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
      ((AffineGroup.mem_lie _).mp v.property).one, smul_zero]
  | add _ _ _ _ ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | mul _ _ _ _ ha hb => rw [map_mul, ((AffineGroup.mem_lie _).mp v.property) _ _, ha,hb,
      mul_zero,mul_zero,add_zero]

/-- A projection from the simultaneous orbit has degree one if its ordinary
and simultaneous differential ranks agree and its row detects all squares. -/
private theorem joint_degree_one (red : G.Reductive) [IsDomain A] [IsDomain B] [IsDomain E]
    {f : E →ₐ[K] X.firstInvariants} (hX : X.OrbitBounds x f)
    (hm : Function.Injective (OrbitRow.middle f))
    {J : Subalgebra K A} {Z : G.AlgebraAction J} {z : J →ₐ[K] K}
    (hZ : Z.orbitAt z = J.val) (hJ : J ≤ G.rightInvariants (X.stabilizer x))
    {i : B →ₐ[K] J} (hi : Function.Injective i) (hiZ : X.Equivariant Z i)
    (hib : ∀ b, (i b).val = X.orbitAt x b)
    (hd : Degree.degree (OrbitRow.middle f).toRingHom hm =
      2 ^ Module.finrank K (LinearMap.range (Z.orbitDifferential z))) :
    Degree.degree i.toRingHom hi = 1 ∧ Local.Squares i.toRingHom := by
  have dense : ∀ a, (∀ g : G.Point K, g.eval (Z.orbitAt z a) = 0) → a = 0 := by
    intro a ha
    rw [hZ] at ha
    apply Subtype.ext
    exact G.separating_of_smooth red.smooth fun g => (ha g).trans (map_zero g.eval).symm
  have hs (a : A) (ha : a ∈ G.rightInvariants (X.stabilizer x)) :
      ∃ b : E, (i (OrbitRow.middle f b)).val = a ^ 2 := by
    obtain ⟨b,hb⟩ := (AlgHom.mem_range _).mp (hX.lower a ha)
    exact ⟨b, (hib _).trans hb⟩
  refine ⟨?_,fun a => ?_⟩
  · have hh := Z.dense_degree z (i.toRingHom.comp (OrbitRow.middle f).toRingHom)
        (hi.comp hm) (by
          intro a
          rw [← Z.first_eq_lie]
          constructor
          · rintro ⟨b,rfl⟩
            exact hiZ.on_first (f b).property
          intro ha
          have hh := Z.orbitAt_square z red.smooth ha
          rw [hZ] at hh
          obtain ⟨u,hu⟩ := (mem_squares_iff (K := K) _).mp hh
          have hu' : u ∈ G.rightInvariants (X.stabilizer x) := by
            let := G.coordinate_char
            intro g hg
            apply frobenius_inj A 2
            change G.rightPull g u ^ 2 = u ^ 2
            rw [← map_pow,hu]
            exact hJ a.property g hg
          obtain ⟨b,hb⟩ := hs u hu'
          exact ⟨b,Subtype.ext (hb.trans hu)⟩) dense
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Degree.degree (OrbitRow.middle f).toRingHom hm by
      rw [hd]; exact Nat.pow_pos (by decide))
    rw [Degree.degree_comp,mul_one,hh,hd]
  · obtain ⟨b,hb⟩ := hs a.val (hJ a.property)
    exact ⟨OrbitRow.middle f b,Subtype.ext hb⟩

end Joint

section RationalMaps

open CharTwo.Lattice CharTwo.Extension.RootWeights CharTwo.Extension.FixedVector

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
/-- If a domain `J` is generated as a `K`-algebra by the images of two injective
`G`-equivariant homomorphisms `i₁ : B₁ →ₐ[K] J` and `i₂ : B₂ →ₐ[K] J` with `B₁` of
finite type over `K` and `Degree.degree i₂.toRingHom hi₂ = 1`, then `Spec B₂ ⇢ Spec B₁`
is a scheme-theoretic dominant `G`-equivariant rational map. -/
theorem dominant_of_degree_one
    {B₁ B₂ J : Type} [CommRing B₁] [Algebra K B₁] [IsDomain B₁] [Algebra.FiniteType K B₁]
    [CommRing B₂] [Algebra K B₂] [IsDomain B₂]
    [CommRing J] [Algebra K J] [IsDomain J]
    {X₁ : G.AlgebraAction B₁} {X₂ : G.AlgebraAction B₂} {Z : G.AlgebraAction J}
    (i₁ : B₁ →ₐ[K] J) (hi₁ : Function.Injective i₁) (heq₁ : X₁.Equivariant Z i₁)
    (i₂ : B₂ →ₐ[K] J) (hi₂ : Function.Injective i₂) (heq₂ : X₂.Equivariant Z i₂)
    (hgen : ∀ a : J, a ∈ Algebra.adjoin K (Set.range i₁ ∪ Set.range i₂))
    (hdeg : Degree.degree i₂.toRingHom hi₂ = 1) :
    DominantEquivariantRationalMap X₁ X₂ := by
  classical
  have cancel_unit : ∀ {R : Type} [CommRing R] {u x y : R},
      IsUnit u → x * u = y * u → x = y := by
    intro R _ u x y hu h
    obtain ⟨v, rfl⟩ := hu
    calc x = x * ↑v * ↑v⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = y * ↑v * ↑v⁻¹ := by rw [h]
      _ = y := by rw [mul_assoc, Units.mul_inv, mul_one]
  have hbir : ∀ a : J, ∃ b c : B₂, c ≠ 0 ∧ a * i₂ c = i₂ b :=
    (Degree.degree_one_iff i₂.toRingHom hi₂).mp hdeg
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := K) (A := B₁)
  choose b c hc hbc using fun x : S => hbir (i₁ x.val)
  let s₀ : B₂ := ∏ x ∈ S.attach, c x
  have hs₀ : s₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => hc x
  -- Subalgebra of elements of `J` whose denominator is cleared by a power of `s₀`.
  let T : Subalgebra K J :=
    { carrier := {a : J | ∃ (n : ℕ) (r : B₂), a * i₂ (s₀ ^ n) = i₂ r}
      mul_mem' := by
        rintro a₁ a₂ ⟨n₁, r₁, h₁⟩ ⟨n₂, r₂, h₂⟩
        refine ⟨n₁ + n₂, r₁ * r₂, ?_⟩
        rw [pow_add, map_mul, map_mul]
        calc a₁ * a₂ * (i₂ (s₀ ^ n₁) * i₂ (s₀ ^ n₂))
            = (a₁ * i₂ (s₀ ^ n₁)) * (a₂ * i₂ (s₀ ^ n₂)) := by ring
          _ = i₂ r₁ * i₂ r₂ := by rw [h₁, h₂]
      one_mem' := ⟨0, 1, by simp⟩
      add_mem' := by
        rintro a₁ a₂ ⟨n₁, r₁, h₁⟩ ⟨n₂, r₂, h₂⟩
        refine ⟨n₁ + n₂, r₁ * s₀ ^ n₂ + r₂ * s₀ ^ n₁, ?_⟩
        rw [pow_add, map_mul, map_add, map_mul, map_mul]
        calc (a₁ + a₂) * (i₂ (s₀ ^ n₁) * i₂ (s₀ ^ n₂))
            = (a₁ * i₂ (s₀ ^ n₁)) * i₂ (s₀ ^ n₂) + (a₂ * i₂ (s₀ ^ n₂)) * i₂ (s₀ ^ n₁) := by ring
          _ = i₂ r₁ * i₂ (s₀ ^ n₂) + i₂ r₂ * i₂ (s₀ ^ n₁) := by rw [h₁, h₂]
      zero_mem' := ⟨0, 0, by simp⟩
      algebraMap_mem' := fun k => ⟨0, algebraMap K B₂ k, by simp⟩ }
  have hT_i₁ : ∀ u : B₁, i₁ u ∈ T := by
    have hle : Algebra.adjoin K (S : Set B₁) ≤ T.comap i₁ := by
      apply Algebra.adjoin_le
      intro x hx
      let x' : S := ⟨x, hx⟩
      let d : B₂ := ∏ y ∈ S.attach.erase x', c y
      have hcd : c x' * d = s₀ := Finset.mul_prod_erase S.attach c (Finset.mem_attach S x')
      refine ⟨1, b x' * d, ?_⟩
      rw [pow_one, ← hcd, map_mul, map_mul, ← mul_assoc]
      exact congrArg (· * i₂ d) (hbc x')
    rw [hS] at hle
    intro u
    exact hle trivial
  have hclear : ∀ a : J, ∃ (n : ℕ) (r : B₂), a * i₂ (s₀ ^ n) = i₂ r := by
    have hle : Algebra.adjoin K (Set.range i₁ ∪ Set.range i₂) ≤ T := by
      apply Algebra.adjoin_le
      rintro _ (⟨u, rfl⟩ | ⟨v, rfl⟩)
      · exact hT_i₁ u
      · exact ⟨0, v, by simp⟩
    intro a
    exact hle (hgen a)
  have hu0 : IsUnit (algebraMap B₂ (Localization.Away s₀) s₀) :=
    IsLocalization.map_units (Localization.Away s₀) (⟨s₀, 1, pow_one s₀⟩ : Submonoid.powers s₀)
  have hun : ∀ n : ℕ, IsUnit (algebraMap B₂ (Localization.Away s₀) (s₀ ^ n)) := fun n => by
    rw [map_pow]
    exact hu0.pow n
  let φFun : J → Localization.Away s₀ := fun a =>
    algebraMap B₂ (Localization.Away s₀) (hclear a).choose_spec.choose *
      ↑((hun (hclear a).choose).unit⁻¹)
  have hφ_eq : ∀ (a : J) (n : ℕ) (r : B₂), a * i₂ (s₀ ^ n) = i₂ r →
      φFun a * algebraMap B₂ (Localization.Away s₀) (s₀ ^ n) =
        algebraMap B₂ (Localization.Away s₀) r := by
    intro a n r har
    set m := (hclear a).choose
    set r' := (hclear a).choose_spec.choose
    have har' : a * i₂ (s₀ ^ m) = i₂ r' := (hclear a).choose_spec.choose_spec
    have hcross : r' * s₀ ^ n = r * s₀ ^ m := by
      apply hi₂
      calc i₂ (r' * s₀ ^ n) = i₂ r' * i₂ (s₀ ^ n) := map_mul i₂ _ _
        _ = (a * i₂ (s₀ ^ m)) * i₂ (s₀ ^ n) := by rw [har']
        _ = (a * i₂ (s₀ ^ n)) * i₂ (s₀ ^ m) := by ring
        _ = i₂ r * i₂ (s₀ ^ m) := by rw [har]
        _ = i₂ (r * s₀ ^ m) := (map_mul i₂ _ _).symm
    have h1 : φFun a * algebraMap B₂ (Localization.Away s₀) (s₀ ^ m) =
        algebraMap B₂ (Localization.Away s₀) r' := by
      dsimp only [φFun, m, r']
      rw [mul_assoc]
      calc algebraMap B₂ (Localization.Away s₀) r' *
              (↑(hun m).unit⁻¹ * algebraMap B₂ (Localization.Away s₀) (s₀ ^ m))
          = algebraMap B₂ (Localization.Away s₀) r' *
              (↑(hun m).unit⁻¹ * ↑(hun m).unit) :=
            congrArg (fun z => algebraMap B₂ (Localization.Away s₀) r' * (↑(hun m).unit⁻¹ * z))
              (hun m).unit_spec.symm
        _ = algebraMap B₂ (Localization.Away s₀) r' := by rw [Units.inv_mul, mul_one]
    apply cancel_unit (hun m)
    calc φFun a * algebraMap B₂ (Localization.Away s₀) (s₀ ^ n) *
            algebraMap B₂ (Localization.Away s₀) (s₀ ^ m)
        = (φFun a * algebraMap B₂ (Localization.Away s₀) (s₀ ^ m)) *
            algebraMap B₂ (Localization.Away s₀) (s₀ ^ n) := by ring
      _ = algebraMap B₂ (Localization.Away s₀) r' *
            algebraMap B₂ (Localization.Away s₀) (s₀ ^ n) := by rw [h1]
      _ = algebraMap B₂ (Localization.Away s₀) (r' * s₀ ^ n) := (map_mul _ _ _).symm
      _ = algebraMap B₂ (Localization.Away s₀) (r * s₀ ^ m) := by rw [hcross]
      _ = algebraMap B₂ (Localization.Away s₀) r *
            algebraMap B₂ (Localization.Away s₀) (s₀ ^ m) := map_mul _ _ _
  let φ : J →ₐ[K] Localization.Away s₀ :=
    { toFun := φFun
      map_one' := by
        have h := hφ_eq 1 0 1 (by simp)
        simpa using h
      map_mul' := fun a₁ a₂ => by
        obtain ⟨n₁, r₁, h₁⟩ := hclear a₁
        obtain ⟨n₂, r₂, h₂⟩ := hclear a₂
        have h12 : a₁ * a₂ * i₂ (s₀ ^ (n₁ + n₂)) = i₂ (r₁ * r₂) := by
          rw [pow_add, map_mul, map_mul]
          calc a₁ * a₂ * (i₂ (s₀ ^ n₁) * i₂ (s₀ ^ n₂))
              = (a₁ * i₂ (s₀ ^ n₁)) * (a₂ * i₂ (s₀ ^ n₂)) := by ring
            _ = i₂ r₁ * i₂ r₂ := by rw [h₁, h₂]
        apply cancel_unit (hun (n₁ + n₂))
        rw [hφ_eq _ _ _ h12, pow_add, map_mul, map_mul]
        calc algebraMap B₂ (Localization.Away s₀) r₁ * algebraMap B₂ (Localization.Away s₀) r₂
            = (φFun a₁ * algebraMap B₂ (Localization.Away s₀) (s₀ ^ n₁)) *
                (φFun a₂ * algebraMap B₂ (Localization.Away s₀) (s₀ ^ n₂)) := by
              rw [hφ_eq a₁ n₁ r₁ h₁, hφ_eq a₂ n₂ r₂ h₂]
          _ = φFun a₁ * φFun a₂ *
                (algebraMap B₂ (Localization.Away s₀) (s₀ ^ n₁) *
                  algebraMap B₂ (Localization.Away s₀) (s₀ ^ n₂)) := by ring
      map_zero' := by
        have h := hφ_eq 0 0 0 (by simp)
        simpa using h
      map_add' := fun a₁ a₂ => by
        obtain ⟨n₁, r₁, h₁⟩ := hclear a₁
        obtain ⟨n₂, r₂, h₂⟩ := hclear a₂
        have h12 : (a₁ + a₂) * i₂ (s₀ ^ (n₁ + n₂)) = i₂ (r₁ * s₀ ^ n₂ + r₂ * s₀ ^ n₁) := by
          rw [pow_add, map_mul, map_add, map_mul, map_mul]
          calc (a₁ + a₂) * (i₂ (s₀ ^ n₁) * i₂ (s₀ ^ n₂))
              = (a₁ * i₂ (s₀ ^ n₁)) * i₂ (s₀ ^ n₂) + (a₂ * i₂ (s₀ ^ n₂)) * i₂ (s₀ ^ n₁) := by ring
            _ = i₂ r₁ * i₂ (s₀ ^ n₂) + i₂ r₂ * i₂ (s₀ ^ n₁) := by rw [h₁, h₂]
        apply cancel_unit (hun (n₁ + n₂))
        rw [hφ_eq _ _ _ h12, pow_add, map_mul, map_add, map_mul, map_mul]
        calc algebraMap B₂ (Localization.Away s₀) r₁ *
                algebraMap B₂ (Localization.Away s₀) (s₀ ^ n₂) +
              algebraMap B₂ (Localization.Away s₀) r₂ *
                algebraMap B₂ (Localization.Away s₀) (s₀ ^ n₁)
            = (φFun a₁ * algebraMap B₂ (Localization.Away s₀) (s₀ ^ n₁)) *
                algebraMap B₂ (Localization.Away s₀) (s₀ ^ n₂) +
              (φFun a₂ * algebraMap B₂ (Localization.Away s₀) (s₀ ^ n₂)) *
                algebraMap B₂ (Localization.Away s₀) (s₀ ^ n₁) := by
              rw [hφ_eq a₁ n₁ r₁ h₁, hφ_eq a₂ n₂ r₂ h₂]
          _ = (φFun a₁ + φFun a₂) *
                (algebraMap B₂ (Localization.Away s₀) (s₀ ^ n₁) *
                  algebraMap B₂ (Localization.Away s₀) (s₀ ^ n₂)) := by ring
      commutes' := fun k => by
        have h := hφ_eq (algebraMap K J k) 0 (algebraMap K B₂ k) (by simp)
        rw [pow_zero, map_one, mul_one, ← IsScalarTower.algebraMap_apply K B₂] at h
        exact h }
  have hφ_i₂ : ∀ r : B₂, φ (i₂ r) = algebraMap B₂ (Localization.Away s₀) r := fun r => by
    have h := hφ_eq (i₂ r) 0 r (by simp)
    change φFun (i₂ r) = algebraMap B₂ (Localization.Away s₀) r
    simpa only [pow_zero, map_one, mul_one] using h
  have hloc_inj : Function.Injective (algebraMap B₂ (Localization.Away s₀)) :=
    IsLocalization.injective (Localization.Away s₀) (M := Submonoid.powers s₀) (by
      rintro _ ⟨n, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hs₀))
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨n, r, har⟩ := hclear a
    have hr0 : r = 0 := by
      apply hloc_inj
      rw [map_zero, ← hφ_eq a n r har]
      change φ a * _ = 0
      rw [ha, zero_mul]
    rw [hr0, map_zero] at har
    have hsnz : i₂ (s₀ ^ n) ≠ 0 := fun hz =>
      pow_ne_zero n hs₀ (hi₂ (hz.trans (map_zero i₂).symm))
    exact (mul_eq_zero.mp har).resolve_right hsnz
  refine ⟨s₀, hs₀, φ.comp i₁, hφ_inj.comp hi₁, ?_⟩
  intro R _ _ p hp g hgp
  let q : J →ₐ[K] R := (awayLiftAlgHom p hp).comp φ
  have hq_i₂ : q.comp i₂ = p := by
    apply AlgHom.ext
    intro r
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hφ_i₂, awayLiftAlgHom_algebraMap]
  have hφ_eqv : (awayLiftAlgHom (X₂.point p g) hgp).comp φ = Z.point q g := by
    apply AlgHom.ext
    intro a
    obtain ⟨n, r, har⟩ := hclear a
    have hunit : IsUnit (X₂.point p g (s₀ ^ n)) := by
      rw [map_pow]
      exact hgp.pow n
    apply cancel_unit hunit
    have hZ_i₂ : ∀ v : B₂, Z.point q g (i₂ v) = X₂.point p g v := fun v => by
      have h := DFunLike.congr_fun (heq₂ q g) v
      rw [hq_i₂] at h
      exact h
    have hL : awayLiftAlgHom (X₂.point p g) hgp (φ a) * X₂.point p g (s₀ ^ n) =
        X₂.point p g r := by
      rw [← awayLiftAlgHom_algebraMap (X₂.point p g) hgp (s₀ ^ n), ← map_mul]
      change awayLiftAlgHom (X₂.point p g) hgp
        (φFun a * algebraMap B₂ (Localization.Away s₀) (s₀ ^ n)) = _
      rw [hφ_eq a n r har, awayLiftAlgHom_algebraMap]
    have hR : Z.point q g a * X₂.point p g (s₀ ^ n) = X₂.point p g r := by
      rw [← hZ_i₂ (s₀ ^ n), ← map_mul, har, hZ_i₂ r]
    exact hL.trans hR.symm
  calc (awayLiftAlgHom (X₂.point p g) hgp).comp (φ.comp i₁)
      = ((awayLiftAlgHom (X₂.point p g) hgp).comp φ).comp i₁ := (AlgHom.comp_assoc _ _ _).symm
    _ = (Z.point q g).comp i₁ := by rw [hφ_eqv]
    _ = X₁.point (q.comp i₁) g := heq₁ q g
    _ = X₁.point ((awayLiftAlgHom p hp).comp (φ.comp i₁)) g := rfl

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem joint_adjoin {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    (X : G.AlgebraAction B) (x : B →ₐ[K] K) (Y : G.AlgebraAction C) (y : C →ₐ[K] K)
    (a : joint X x Y y) :
    a ∈ Algebra.adjoin K (Set.range (jointLeft X x Y y) ∪ Set.range (jointRight X x Y y)) := by
  let S := Algebra.adjoin K (Set.range (jointLeft X x Y y) ∪ Set.range (jointRight X x Y y))
  have hle : joint X x Y y ≤ S.map (joint X x Y y).val := by
    apply Algebra.adjoin_le
    rintro _ (⟨b, rfl⟩ | ⟨c, rfl⟩)
    · exact ⟨jointLeft X x Y y b, Algebra.subset_adjoin (Or.inl ⟨b, rfl⟩), rfl⟩
    · exact ⟨jointRight X x Y y c, Algebra.subset_adjoin (Or.inr ⟨c, rfl⟩), rfl⟩
  obtain ⟨a', ha', ha'_eq⟩ := hle a.property
  exact Subtype.ext ha'_eq ▸ ha'

omit [IsAlgClosed K] in
private theorem involutionEval_translate (s : G.Smooth)
    {n y : G.Point K} (hn : n ^ 2 = 1) (hy : y ^ 2 = 1) (u : G.Point K)
    (he : u * n * u⁻¹ = y) :
    involutionEval y hy = (involutionEval n hn).comp ((G.involutionAction s).act u⁻¹) := by
  apply AlgHom.ext
  intro b
  obtain ⟨a, rfl⟩ := Inversion.restrict_surjective G.σ b
  rw [involutionEval_restrict, AlgHom.comp_apply, ← AlgebraAction.orbitAt_eval]
  have hbase : base K n = n := Point.ext (AlgHom.ext fun _ => Algebra.algebraMap_self_apply _)
  have horb := DFunLike.congr_fun (involution_orbit_test n hn s u) a
  rw [hbase, he] at horb
  exact horb.symm

omit [IsAlgClosed K] in
private theorem stabilizer_cone_iff (s : G.Smooth)
    (x : {v : G.lie // G.rsq v = 0}) (g : G.Point K) :
    g ∈ (G.coneAction s).stabilizer (coneEval x.1 x.2) ↔ localAd g x.1 = x.1 := by
  rw [AlgebraAction.mem_stabilizer]
  have hx' : G.rsq (localAd g⁻¹ x.1) = 0 := by rw [localAd_sq, x.2, map_zero]
  have htr := coneEval_translate s x.1 x.2 g⁻¹ hx' rfl
  rw [inv_inv] at htr
  rw [← htr]
  constructor
  · intro h
    have hx : localAd g⁻¹ x.1 = x.1 :=
      congrArg Subtype.val (eval_injective ⟨localAd g⁻¹ x.1, hx'⟩ x h)
    have h2 := congrArg (localAd g) hx
    rw [← localAd_mul, mul_inv_cancel, localAd_one] at h2
    exact h2.symm
  · intro h
    have hx : localAd g⁻¹ x.1 = x.1 := by
      have h2 := congrArg (localAd g⁻¹) h
      rw [← localAd_mul, inv_mul_cancel, localAd_one] at h2
      exact h2.symm
    apply AlgHom.ext
    intro b
    obtain ⟨a, rfl⟩ := G.polyD.restrict_surjective b
    rw [coneEval_poly, coneEval_poly, hx]

omit [IsAlgClosed K] in
private theorem stabilizer_involution_iff (s : G.Smooth)
    (y : {g : G.Point K // g ^ 2 = 1}) (g : G.Point K) :
    g ∈ (G.involutionAction s).stabilizer (involutionEval y.1 y.2) ↔ g * y.1 * g⁻¹ = y.1 := by
  rw [AlgebraAction.mem_stabilizer]
  have hy' : (g⁻¹ * y.1 * g) ^ 2 = 1 := by
    rw [sq]
    calc g⁻¹ * y.1 * g * (g⁻¹ * y.1 * g) = g⁻¹ * (y.1 * y.1) * g := by group
      _ = g⁻¹ * y.1 ^ 2 * g := by rw [sq]
      _ = 1 := by rw [y.2, mul_one, inv_mul_cancel]
  have htr := involutionEval_translate s y.2 hy' g⁻¹ (by rw [inv_inv])
  rw [inv_inv] at htr
  rw [← htr]
  constructor
  · intro h
    have hpt : (⟨g⁻¹ * y.1 * g, hy'⟩ : {p : G.Point K // p ^ 2 = 1}) = y :=
      (G.involutionPoints (R := K)).symm.injective h
    have h1 : g⁻¹ * y.1 * g = y.1 := congrArg Subtype.val hpt
    calc g * y.1 * g⁻¹ = g * (g⁻¹ * y.1 * g) * g⁻¹ := by rw [h1]
      _ = y.1 := by group
  · intro h
    have h1 : g⁻¹ * y.1 * g = y.1 := by
      calc g⁻¹ * y.1 * g = g⁻¹ * (g * y.1 * g⁻¹) * g := by rw [h]
        _ = y.1 := by group
    have hsub : (⟨g⁻¹ * y.1 * g, hy'⟩ : {p : G.Point K // p ^ 2 = 1}) = y := Subtype.ext h1
    exact congrArg (fun p : {p : G.Point K // p ^ 2 = 1} => involutionEval p.1 p.2) hsub

/-- **UNCONDITIONAL, CLASSIFICATION-FREE `(4) ⇒ (1)` IN BOTH DIRECTIONS**:
mod-2 linear independence of cascade coroots produces scheme-theoretic dominant
`G`-equivariant rational maps `N ⇢ I` AND `I ⇢ N` simultaneously via the closure
of the joint orbit of `(x, E(x))`. -/
theorem dominantRational_both_of_indep (red : G.Reductive) :
    CascadeCorootsMod2Indep red →
      DominantEquivariantRationalMap (G.involutionAction red.smooth) (G.coneAction red.smooth) ∧
      DominantEquivariantRationalMap (G.coneAction red.smooth) (G.involutionAction red.smooth) := by
  intro hi
  let := red.domain
  let := G.finite_lie
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨n, hn, x, o, r, hfix⟩ := cascade_test red (hi F d)
  let := o.lie.domain
  let := o.group.domain
  let := o.lie.bounds.domain
  let := o.group.bounds.domain
  let y := expPoint red x
  obtain ⟨g, _, c, _, _, _, hy_conj⟩ := meet_cells o.group o.lie (dense_of_row o.lie)
  let u : G.Point K := g⁻¹ * c
  have hu : u * n * u⁻¹ = y.1 := by
    calc u * n * u⁻¹ = g⁻¹ * (c * n * c⁻¹) * g := by dsimp only [u]; group
      _ = g⁻¹ * (g * y.1 * g⁻¹) * g := by rw [← hy_conj]
      _ = y.1 := by group
  let X_N := G.coneAction red.smooth
  let p_N := coneEval x.1 x.2
  let X_I := G.involutionAction red.smooth
  let p_I := involutionEval y.1 y.2
  have htr : p_I = (involutionEval n hn).comp (X_I.act u⁻¹) :=
    involutionEval_translate red.smooth hn y.2 u hu
  have hbounds_N : X_N.OrbitBounds p_N red.extEvaluation.toAlgHom := o.lie.bounds
  have hbounds_I : X_I.OrbitBounds p_I red.tateEvaluation.toAlgHom :=
    o.group.bounds.translate htr
  let J := joint X_N p_N X_I p_I
  obtain ⟨Z, hZ_eq, hZ_orb⟩ := joint_action X_N p_N X_I p_I red.smooth
  let z : J →ₐ[K] K := G.ε.comp J.val
  have hLeft_eq : X_N.Equivariant Z (jointLeft X_N p_N X_I p_I) :=
    orbit_leg_equivariant red.smooth hZ_eq fun _ => rfl
  have hRight_eq : X_I.Equivariant Z (jointRight X_N p_N X_I p_I) :=
    orbit_leg_equivariant red.smooth hZ_eq fun _ => rfl
  have hLeft_inj : Function.Injective (jointLeft X_N p_N X_I p_I) :=
    fun _ _ h => o.lie.locus_embedding (congrArg Subtype.val h)
  have hRight_inj : Function.Injective (jointRight X_N p_N X_I p_I) := by
    have hcancel : ∀ w : A, G.rightPull u⁻¹ (G.rightPull u w) = w := fun w => by
      rw [← AlgHom.comp_apply, ← G.rightPull_mul, inv_mul_cancel, G.rightPull_one]
      rfl
    intro a b hab
    have h1 : X_I.orbitAt p_I a = X_I.orbitAt p_I b := congrArg Subtype.val hab
    rw [orbitAt_translate htr, orbitAt_translate htr] at h1
    have h2 := congrArg (G.rightPull u⁻¹) h1
    rw [hcancel, hcancel] at h2
    exact o.group.locus_embedding h2
  have hstab : X_N.stabilizer p_N = X_I.stabilizer p_I := by
    ext h
    rw [stabilizer_cone_iff red.smooth x h, stabilizer_involution_iff red.smooth y h]
    exact (stabilizer_expPoint_eq red x h).symm
  have hJ_N : J ≤ G.rightInvariants (X_N.stabilizer p_N) := joint_fixed X_N p_N X_I p_I hstab
  have hJ_I : J ≤ G.rightInvariants (X_I.stabilizer p_I) := hstab ▸ hJ_N
  have hker_le : (X_N.orbitDifferential p_N).ker ≤ (X_I.orbitDifferential p_I).ker := by
    rw [coneDifferential_ker red.smooth x.1 x.2, involutionDifferential_ker red.smooth y.1 y.2]
    intro v hv
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
    rw [LinearMap.mem_ker] at hv
    rw [hfix v hv, ← one_smul K v, ← add_smul, CharTwo.add_self_eq_zero, zero_smul]
  have hker_Z : (Z.orbitDifferential z).ker = (X_N.orbitDifferential p_N).ker :=
    joint_kernel hZ_orb hker_le
  have hrank_Z_N : Module.finrank K (LinearMap.range (Z.orbitDifferential z)) =
      Module.finrank K (LinearMap.range (X_N.orbitDifferential p_N)) := by
    have h1 := (Z.orbitDifferential z).finrank_range_add_finrank_ker
    have h2 := (X_N.orbitDifferential p_N).finrank_range_add_finrank_ker
    rw [hker_Z] at h1
    omega
  have hrank_Z_I : Module.finrank K (LinearMap.range (Z.orbitDifferential z)) =
      Module.finrank K (LinearMap.range (X_I.orbitDifferential (involutionEval n hn))) := by
    rw [hrank_Z_N, r.lie.rank, r.group.rank]
  have hd_N : Degree.degree (OrbitRow.middle red.extEvaluation.toAlgHom).toRingHom
        o.lie.middle_injective =
      2 ^ Module.finrank K (LinearMap.range (Z.orbitDifferential z)) := by
    rw [hrank_Z_N]
    exact o.lie.middle_degree red.smooth
  have hd_I : Degree.degree (OrbitRow.middle red.tateEvaluation.toAlgHom).toRingHom
        o.group.middle_injective =
      2 ^ Module.finrank K (LinearMap.range (Z.orbitDifferential z)) := by
    rw [hrank_Z_I]
    exact o.group.middle_degree red.smooth
  have hdeg_N : Degree.degree (jointLeft X_N p_N X_I p_I).toRingHom hLeft_inj = 1 :=
    (joint_degree_one red hbounds_N o.lie.middle_injective hZ_orb hJ_N
      hLeft_inj hLeft_eq (fun _ => rfl) hd_N).1
  have hdeg_I : Degree.degree (jointRight X_N p_N X_I p_I).toRingHom hRight_inj = 1 :=
    (joint_degree_one red hbounds_I o.group.middle_injective hZ_orb hJ_I
      hRight_inj hRight_eq (fun _ => rfl) hd_I).1
  refine ⟨?_, ?_⟩
  · exact dominant_of_degree_one
      (jointRight X_N p_N X_I p_I) hRight_inj hRight_eq
      (jointLeft X_N p_N X_I p_I) hLeft_inj hLeft_eq
      (fun a => by rw [Set.union_comm]; exact joint_adjoin X_N p_N X_I p_I a)
      hdeg_N
  · exact dominant_of_degree_one
      (jointLeft X_N p_N X_I p_I) hLeft_inj hLeft_eq
      (jointRight X_N p_N X_I p_I) hRight_inj hRight_eq
      (joint_adjoin X_N p_N X_I p_I)
      hdeg_I

/-- Unconditional `(4) ⇒ (1)` in the forward direction `N ⇢ I`. -/
theorem dominantRational_cone_to_inv_of_indep (red : G.Reductive) :
    CascadeCorootsMod2Indep red →
      DominantEquivariantRationalMap (G.involutionAction red.smooth) (G.coneAction red.smooth) :=
  fun h => (dominantRational_both_of_indep red h).1

/-- Unconditional `(4) ⇒ (1)` in the reverse direction `I ⇢ N`. -/
theorem dominantRational_inv_to_cone_of_indep (red : G.Reductive) :
    CascadeCorootsMod2Indep red →
      DominantEquivariantRationalMap (G.coneAction red.smooth) (G.involutionAction red.smooth) :=
  fun h => (dominantRational_both_of_indep red h).2

/-- **UNCONDITIONAL, CLASSIFICATION-FREE `(4) ↔ (1)`** (symmetric form):
mod-2 linear independence of cascade coroots is equivalent to the existence of a
scheme-theoretic dominant `G`-equivariant rational map `N ⇢ I` or `I ⇢ N`. -/
theorem cascadeCorootsMod2Indep_iff_dominantRationalSymm (red : G.Reductive) :
    CascadeCorootsMod2Indep red ↔ HasDominantEquivariantRationalMapSymm red :=
  ⟨fun h => Or.inl (dominantRational_cone_to_inv_of_indep red h),
   dominantRationalSymm_implies_cascadeCorootsMod2Indep red⟩

/-- **UNCONDITIONAL, CLASSIFICATION-FREE `(4) ↔ (1)` IN BOTH DIRECTIONS**:
mod-2 linear independence of cascade coroots is equivalent to the simultaneous existence
of scheme-theoretic dominant `G`-equivariant rational maps `N ⇢ I` AND `I ⇢ N`. -/
theorem cascadeCorootsMod2Indep_iff_dominantRational_both (red : G.Reductive) :
    CascadeCorootsMod2Indep red ↔
      DominantEquivariantRationalMap (G.involutionAction red.smooth) (G.coneAction red.smooth) ∧
      DominantEquivariantRationalMap (G.coneAction red.smooth) (G.involutionAction red.smooth) :=
  ⟨dominantRational_both_of_indep red,
   fun h => dominantRationalSymm_implies_cascadeCorootsMod2Indep red (Or.inl h.1)⟩

open CharTwo.ExtensionA204.ChowObstruction in
/-- **Upgraded Unconditional Core of Theorem D (`thm:exponential`)**:
combines `IntegrationDischarge.thm_exponential_unconditional_core` with the new
unconditional, classification-free equivalences:
- `(4) ↔ (1_symm)` and `(4) ↔ (1_N⇢I ∧ 1_I⇢N)` (both directions!),
- `(4) ↔ (3_single_point)` (`∃ x, DenseConeOrbit red x ∧ FixesKernelAt red x`),
- defect-zero `(∃ F d, d.f = 0) ⇒ (5)` (`ConeOrNormHasGoodFiltration red`). -/
theorem thm_exponential_upgraded_core (red : G.Reductive) :
    (ExpIsVarietyIso red → HasDominantEquivariantRationalMapSymm red) ∧
    (ExpIsVarietyIso red → ExpActsTriviallyOnKerAd red) ∧
    (ExpIsVarietyIso red → AbstractVarietyIso K G) ∧
    (AbstractVarietyIso K G → StableAbstractVarietyIso K G) ∧
    (StableAbstractVarietyIso K G → A1Contractible K G.Involutions) ∧
    (HasDominantEquivariantRationalMapSymm red ↔ CascadeCorootsMod2Indep red) ∧
    ((DominantEquivariantRationalMap (G.involutionAction red.smooth) (G.coneAction red.smooth) ∧
      DominantEquivariantRationalMap (G.coneAction red.smooth) (G.involutionAction red.smooth)) ↔
      CascadeCorootsMod2Indep red) ∧
    ((∃ x, DenseConeOrbit red x ∧ FixesKernelAt red x) ↔ CascadeCorootsMod2Indep red) ∧
    (ExpActsTriviallyOnKerAd red → CascadeCorootsMod2Indep red) ∧
    (ConeOrNormHasGoodFiltration red → CascadeCorootsMod2Indep red) ∧
    ((∃ (F : G.Flag) (d : F.Data), d.f = 0) → ConeOrNormHasGoodFiltration red) ∧
    (CascadeCorootsMod2Indep red →
      ∀ (F : G.Flag) (d : F.Data), AntiFixedCocharEqCascadeSpan d ∧ NoExtraLongNegatedRoot d) := by
  have core := thm_exponential_unconditional_core red
  refine ⟨core.1, core.2.1, core.2.2.1, core.2.2.2.1, core.2.2.2.2.1,
    (cascadeCorootsMod2Indep_iff_dominantRationalSymm red).symm,
    (cascadeCorootsMod2Indep_iff_dominantRational_both red).symm,
    exists_dense_test_iff red,
    core.2.2.2.2.2.2.1,
    core.2.2.2.2.2.2.2.1,
    fun ⟨_, _, hf⟩ => good_of_defect_zero red hf,
    core.2.2.2.2.2.2.2.2⟩

end RationalMaps

#print axioms ordinary_eval
#print axioms ordinary_equivariant
#print axioms Normalizes.integral
#print axioms Normalizes.surjective
#print axioms ordinary_normalizes
#print axioms full_normalizations
#print axioms good_of_defect_zero
#print axioms dense_of_row
#print axioms DenseConeOrbit.hits
#print axioms FixesKernelAt.translate
#print axioms single_point_implies_independence
#print axioms no_quadratic_correction
#print axioms eta_root_bound
#print axioms kernel_nonpositive
#print axioms lower_product_on_nonpositive
#print axioms single_point_iff_at_flag
#print axioms single_point_iff
#print axioms exists_dense_test_iff
#print axioms joint_kernel
#print axioms dominant_of_degree_one
#print axioms dominantRational_both_of_indep
#print axioms dominantRational_cone_to_inv_of_indep
#print axioms dominantRational_inv_to_cone_of_indep
#print axioms cascadeCorootsMod2Indep_iff_dominantRationalSymm
#print axioms cascadeCorootsMod2Indep_iff_dominantRational_both
#print axioms thm_exponential_upgraded_core

end
end CharTwo.AstraSprint.TheoremD
