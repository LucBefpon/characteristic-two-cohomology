import TargetBridgeTests
import IndBExactCover

/-!
# Cancelling a flat affine cover of an open

Flatness controls germs even with zero divisors. For a flat ring map,
an element annihilating the image of a coordinate is a linear combination
of images of annihilators of that coordinate. Apply this at each prime
and use the actual coordinate formula for the map on stalks.
-/
namespace EvePair
open TopologicalSpace PrimeSpectrum CharTwo.OrbitOpen QuotAtlas TargetBridge TargetBridge.LRS
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

/-- The annihilator of a coordinate after flat extension lies in any ideal
containing the image of its original annihilator. -/
theorem flat_annihilator (h : Flat R S) {a : R} {t : S} {I : Ideal S}
    (ha : ∀ r : R, r * a = 0 → algebraMap R S r ∈ I)
    (ht : t * algebraMap R S a = 0) : t ∈ I := by
  let m := LinearMap.mulRight R a
  have ex : Function.Exact m.ker.subtype m := by
    intro x
    exact ⟨fun e => ⟨⟨x,e⟩,rfl⟩,fun ⟨y,e⟩ => (congrArg m e.symm).trans y.property⟩
  have hz : m.lTensor S (t ⊗ₜ[R] (1 : R)) = 0 := by
    apply (TensorProduct.rid R S).injective
    rw [LinearMap.lTensor_tmul,TensorProduct.rid_tmul,map_zero,Algebra.smul_def]
    change algebraMap R S (1 * a) * t = 0
    rw [one_mul,mul_comm,ht]
  obtain ⟨w,hw⟩ := (IndB.preserve h ex _).mp hz
  have H : TensorProduct.rid R S (m.ker.subtype.lTensor S w) ∈ I := by
    clear hw
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add]; exact I.add_mem hx hy
    | tmul b r =>
      rw [LinearMap.lTensor_tmul,TensorProduct.rid_tmul,Algebra.smul_def]
      exact I.mul_mem_right b (ha r.val r.property)
  rwa [hw,TensorProduct.rid_tmul,one_smul] at H

end

variable {K R S Y : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] {U : Set R} [TopologicalSpace Y]

/-- Injectivity on the stalk at *each* prime upstairs. No domain hypothesis. -/
theorem flat_stalk {i : R →ₐ[K] S} (hi : FlatMap i) (x : PrimeSpectrum S) :
    Function.Injective ((Spec.map i).map x) := by
  let p := comap i.toRingHom x
  let f : Localization.AtPrime p.asIdeal →ₐ[K] Localization.AtPrime x.asIdeal := (Spec.map i).map x
  change Function.Injective f
  intro s t e
  obtain ⟨a,b,hb,he⟩ := (Spec.chart K R).present ⟨p,trivial⟩ (s-t)
  change (s-t) * Chart.atCoord K p b = Chart.atCoord K p a at he
  have eq : f (s-t) = 0 := (map_sub f s t).trans (sub_eq_zero.mpr e)
  have hz : Chart.atCoord K x (i a) = 0 :=
    (Spec.map_coord i x a).symm.trans ((congrArg f he.symm).trans
      ((map_mul f _ _).trans ((congrArg (· * f (Chart.atCoord K p b)) eq).trans (zero_mul _))))
  obtain ⟨d,hd⟩ := (IsLocalization.map_eq_zero_iff x.asIdeal.primeCompl
    (Localization.AtPrime x.asIdeal) (i a)).mp hz
  have ha : Chart.atCoord K p a = 0 := by
    by_contra hne
    let := i.toAlgebra
    refine d.property (flat_annihilator (R := R) (S := S) hi (a := a) ?_ hd)
    intro r hr
    by_contra hn
    exact hne ((IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl
      (Localization.AtPrime p.asIdeal) a).mpr ⟨⟨r,hn⟩,hr⟩)
  have un : IsUnit (Chart.atCoord K p b) := ((Spec.chart K R).unit ⟨p,trivial⟩ b).mpr hb
  exact sub_eq_zero.mp (un.mul_right_cancel (he.trans (ha.trans (zero_mul _).symm)))

/-- A lift of each residue-field test, possibly over an fppf extension,
suffices to lift the corresponding prime. No closed-point density is used. -/
theorem surjective_of_lifts (w : Test K U S)
    (h : ∀ {L : Type} [Field L] [Algebra K L] (p : Test K U L), LocallyLifts w.val p.val) :
    Function.Surjective (asMap w).pt := by
  intro z
  obtain ⟨L,_,_,p,hp⟩ := residue_test K z.val
  obtain ⟨T,_,_,u,v,hu,hv⟩ := h ⟨p,(locus_field p hp U).mp z.property⟩
  let := hu.injective.nontrivial
  obtain ⟨M,hM⟩ := Ideal.exists_maximal T
  refine ⟨comap v.toRingHom ⟨M,hM.isPrime⟩,Subtype.ext (PrimeSpectrum.ext (Ideal.ext fun b => ?_))⟩
  change v (w.val b) ∈ M ↔ b ∈ z.val.asIdeal
  rw [←show u (p b) = v (w.val b) from DFunLike.congr_fun hv b,←hp]
  constructor
  · intro hb
    by_contra hn
    exact hM.ne_top (M.eq_top_of_isUnit_mem hb ((isUnit_iff_ne_zero.mpr hn).map u))
  intro hb
  rw [hb,map_zero]
  exact M.zero_mem

/-- A pointwise surjection with injective stalk maps detects equality into
any locally ringed space over K, including non-affine targets. -/
theorem cancel_stalk_cover {Z D : Type} [TopologicalSpace Z] [TopologicalSpace D]
    {L : LRS K Z} {T : LRS K D} (q : Hom T L) (hq : Function.Surjective q.pt)
    (hinj : ∀ x, Function.Injective (q.map x)) (P : LRS K Y) :
    Function.Injective (fun f : Hom L P => f.comp q) := by
  intro f g e
  apply Hom.ext
  · funext z
    obtain ⟨x,rfl⟩ := hq z
    exact congrArg (fun v => Hom.pt v x) e
  · intro z V hf hg s
    obtain ⟨x,rfl⟩ := hq z
    apply hinj x
    exact Hom.of_eq (U := V) e x hf hg s

#print axioms flat_annihilator
#print axioms flat_stalk
#print axioms surjective_of_lifts
#print axioms cancel_stalk_cover

end
end EvePair
