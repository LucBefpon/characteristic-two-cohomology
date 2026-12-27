import PhaseTwo.ManuscriptGorensteinIntegral

/-!
# Comparison of ordinary orbit closures for the derived subgroup and the ambient group
-/
namespace PhaseTwo.ManuscriptGorenstein
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.ManuscriptOrdinary
open _root_.PhaseTwo.ManuscriptNormal
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P}
open CharTwo.Extension.TangentAndRees CharTwo.Extension.FaceData
open CharTwo.Extension.Splitting CharTwo.ExtensionA204.IntegrationDischarge
variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

open _root_.PhaseTwo.Derived _root_.PhaseTwo.Normalize
variable [Algebra.FiniteType K B] {H : AffineGroup K B}

theorem test (red : G.Reductive) (x : Null G) (a : G.Involutions) :
    a ∈ groupIdeal red x ↔ ∀ (g z : G.Point K) (hz : z^2 = 1),
      g * (expPoint red x).val * g⁻¹ = z → involutionEval z hz a = 0 := by
  constructor
  · exact fun h g _ hz hg => group_zero red h hz (isConj_iff.mpr ⟨g,hg⟩)
  intro h
  rw [ideal_is_kernel,orbitKernel_mem]
  intro g
  have hv := h g⁻¹ _ (by rw [conj_pow,(expPoint red x).property,mul_one,mul_inv_cancel]) rfl
  rw [involutionEval_translate red.smooth (expPoint red x).property _ g⁻¹ rfl,inv_inv] at hv
  exact hv

theorem cover_ideal (red : G.Reductive) (rh : H.Reductive) (π : H.Hom G)
    (hg : (π.point (R := K)).range ⊔ Subgroup.center (G.Point K) = ⊤)
    (x : Null G) (y : Null H)
    (he : π.point (expPoint rh y).val = (expPoint red x).val) (b : G.Involutions) :
    π.pullI b ∈ groupIdeal rh y ↔ b ∈ groupIdeal red x := by
  rw [test,test]
  constructor
  · intro h g z hz hgz
    obtain ⟨_,⟨u,rfl⟩,c,hc,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
      (show g ∈ (π.point (R := K)).range ⊔ Subgroup.center (G.Point K) by
        rw [hg]; exact Subgroup.mem_top _)
    have hp : π.point (u * (expPoint rh y).val * u⁻¹) = z := by
      rw [mul_inv_rev,mul_assoc _ c,← Subgroup.mem_center_iff.mp hc (expPoint red x).val,
        ← mul_assoc,← mul_assoc,mul_inv_cancel_right] at hgz
      rw [map_mul,map_mul,map_inv,he,hgz]
    have ht : (u * (expPoint rh y).val * u⁻¹)^2 = 1 := by
      rw [conj_pow,(expPoint rh y).property,mul_one,mul_inv_cancel]
    clear hgz
    subst z
    exact (involution_pull π ht hz b).symm.trans (h u _ ht rfl)
  intro h u z hz huz
  have hj : (π.point z)^2 = 1 := by rw [← map_pow,hz,map_one]
  rw [involution_pull π hz hj]
  apply h (π.point u)
  rw [← he,← huz,map_mul,map_mul,map_inv]

omit [Algebra.FiniteType K B] [CharP K 2] [IsAlgClosed K] in
def quotient_by (p : B →ₐ[K] C) (hp : Function.Bijective p) (I : Ideal B) (J : Ideal C)
    (h : ∀ b, p b ∈ J ↔ b ∈ I) :
    (B ⧸ I) ≃ₐ[K] (C ⧸ J) := by
  let e := AlgEquiv.ofBijective p hp
  have hm : I = J.comap (e : B →+* C) := Ideal.ext fun b => (h b).symm
  refine Ideal.quotientEquivAlg I J e ?_
  rw [hm]
  exact (Ideal.map_comap_of_surjective (e : B →+* C) e.surjective J).symm

theorem by_comparison (red : G.Reductive) (rh : H.Reductive) (π : H.Hom G)
    (hg : (π.point (R := K)).range ⊔ Subgroup.center (G.Point K) = ⊤)
    (hp : Function.Bijective π.pullI) (x : Null G)
    (h : ∀ y : Null H, Gorenstein (orbit_normal rh y)) :
    Gorenstein (orbit_normal red x) := by
  obtain ⟨y,he⟩ := lift red rh π hp x
  exact from_quotient red rh x y (quotient_by π.pullI hp (groupIdeal red x) (groupIdeal rh y)
    (cover_ideal red rh π hg x y he)) (h y)

theorem by_derived (red : G.Reductive) (x : Null G)
    (h : ∀ y : Null (Hull.scheme (_root_.commutator (G.Point K))),
      Gorenstein (orbit_normal (derived_reductive red) y)) :
    Gorenstein (orbit_normal red x) :=
  by_comparison red (derived_reductive red) (Hull.incl (_root_.commutator (G.Point K)))
    (derived_center red) (ManuscriptNormal.derived red) x h

end
end PhaseTwo.ManuscriptGorenstein
