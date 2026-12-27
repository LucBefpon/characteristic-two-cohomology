import PhaseTwo.NormalizeLift
import PhaseTwo.RepCommon

/-!
# Contraction on each normalized Lie orbit closure

Dilation is first defined on the actual polynomial quotient. Its endpoint
at one makes the lifted homomorphism injective before normalization.
-/
namespace PhaseTwo.Normalize
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD CharTwo.ExtensionA204.ChowObstruction
open CharTwo.Extension.TangentAndRees
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K B S R : Type} [Field K] [CharP K 2] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing R] [Algebra K R] {i : B →ₐ[K] S}

open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.ExtensionA204.FaceAndDoubleRees
open _root_.PhaseTwo.Orbit

section PolynomialQuotient
omit [CharP K 2]
variable {ι : Type} (f : MvPolynomial ι K →ₐ[K] B)

def dilate : MvPolynomial ι K →ₐ[K] Polynomial B :=
  MvPolynomial.aeval fun i => Polynomial.C (f (MvPolynomial.X i)) * Polynomial.X

theorem dilate_homogeneous {q : ℕ} {p : MvPolynomial ι K} (hp : p.IsHomogeneous q) :
    dilate f p = Polynomial.C (f p) * Polynomial.X ^ q := by
  classical
  rw [p.as_sum,map_sum,map_sum,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = q := by
    simpa [Finsupp.weight_apply,Finsupp.sum] using hp (MvPolynomial.mem_support_iff.mp hs)
  have he (i : ι) : dilate f (MvPolynomial.X i) =
      Polynomial.C (f (MvPolynomial.X i)) * Polynomial.X := MvPolynomial.aeval_X _ i
  have hc (a : K) : dilate f (MvPolynomial.C a) = Polynomial.C (f (MvPolynomial.C a)) := by
    rw [MvPolynomial.C_eq_algebraMap,AlgHom.commutes,AlgHom.commutes,
      IsScalarTower.algebraMap_apply K B (Polynomial B)]
    rfl
  rw [MvPolynomial.monomial_eq,map_mul,map_mul,map_mul,hc,Finsupp.prod,map_prod,map_prod,map_prod]
  simp_rw [map_pow,he,mul_pow]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hd,mul_assoc]

theorem homogeneous_quotient [Nontrivial B] (hf : Function.Surjective f)
    (hh : ∀ p, f p = 0 → ∀ q, f (MvPolynomial.homogeneousComponent q p) = 0) :
    A1Contractible K B := by
  have hker : RingHom.ker f.toRingHom ≤ RingHom.ker (dilate f).toRingHom := by
    intro p hp
    change dilate f p = 0
    rw [← MvPolynomial.sum_homogeneousComponent p,map_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [dilate_homogeneous f (MvPolynomial.homogeneousComponent_isHomogeneous q p),
      hh p hp q,map_zero,zero_mul]
  let W (q : ℕ) := Submodule.map f.toLinearMap (MvPolynomial.homogeneousSubmodule ι K q)
  apply a1Contractible_of_natGraded W _ _ (f.liftOfSurjective hf _ hker)
  · rintro q _ ⟨p,hp,rfl⟩
    exact (AlgHom.liftOfSurjective_apply f hf _ hker p).trans
      (dilate_homogeneous f ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hp))
  · rw [eq_top_iff]
    intro x _
    obtain ⟨p,rfl⟩ := hf x
    rw [← MvPolynomial.sum_homogeneousComponent p,map_sum]
    refine Submodule.sum_mem _ fun d _ => Submodule.mem_iSup_of_mem d ?_
    exact ⟨MvPolynomial.homogeneousComponent d p,MvPolynomial.homogeneousComponent_mem d p,rfl⟩
  rintro _ ⟨p,hp,rfl⟩
  have hp0 : p = MvPolynomial.C (p.coeff 0) :=
    Vertex.Hom.constant (Vertex.hom_nat.mpr ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hp))
  refine ⟨p.coeff 0,?_⟩
  change f p = _
  conv_lhs => rw [hp0,MvPolynomial.C_eq_algebraMap,AlgHom.commutes]

theorem stable_contract {j : ℕ}
    (e : MvPolynomial (Fin j) B ≃ₐ[K] MvPolynomial (Fin j) R) (hc : A1Contractible K R) :
    A1Contractible K B := by
  let i := IsScalarTower.toAlgHom K B (MvPolynomial (Fin j) B)
  let r : MvPolynomial (Fin j) B →ₐ[K] B := (MvPolynomial.aeval (0 : Fin j → B)).restrictScalars K
  apply a1Contractible_of_retract i r _ (a1Contractible_of_equiv e
    (a1Contractible_of_mvPolynomial (Fin j) hc))
  ext x
  simp [r,i]

end PolynomialQuotient

variable [IsAlgClosed K] {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

theorem lie_contract (red : G.Reductive) (x : Null G) :
    A1Contractible K (Coord x.property) := by
  let := (atRep x.property).toRingHom.domain_nontrivial
  let f := (quotient x.property).comp G.polyD.restrict
  apply homogeneous_quotient f ((quotient_surjective x.property).comp G.polyD.restrict_surjective)
  intro p hp q
  have hs := orbitClosureIdeal_dilationStable_of_scaling G x.property (Rep.scalable red x.property)
  exact (quotient_zero x.property _).mpr (coneProj_mem_of_dilationStable G hs
    ((quotient_zero x.property _).mp hp) q)

theorem normalized_lie_contract (red : G.Reductive) (x : Null G) [IsDomain (Coord x.property)] :
    A1Contractible K (integralClosure (Coord x.property) (FractionRing (Coord x.property))) := by
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  have hn := Rep.chain_normalizes red (restriction_and_images red x).2.2.1
  obtain ⟨e,_⟩ := Rep.normalization_equiv hn
  exact a1Contractible_of_equiv e (contract hn (lie_contract red x))

theorem orbit_contract_of_stable (red : G.Reductive) (x : Null G)
    [IsDomain (Coord x.property)] [IsDomain (GroupCoord red x)] {j : ℕ}
    (e : MvPolynomial (Fin j) (integralClosure (GroupCoord red x) (FractionRing (GroupCoord red x))) ≃ₐ[K]
      MvPolynomial (Fin j) (integralClosure (Coord x.property) (FractionRing (Coord x.property)))) :
    A1Contractible K (Rep.orbit_normal red x) := by
  obtain ⟨f,_⟩ := Rep.normalization_equiv (Rep.group_normalization red x)
  exact a1Contractible_of_equiv f.symm (stable_contract e (normalized_lie_contract red x))

end
end PhaseTwo.Normalize
