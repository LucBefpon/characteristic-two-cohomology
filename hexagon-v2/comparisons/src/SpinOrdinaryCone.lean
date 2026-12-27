import SpinNatural
import SpinFamilyMap

/-!
# The ordinary matrix rank ideals on the represented reduced cone

The defining ideal is the one in SO.Ordinary. Its top-rank quotient
is the represented group's reduced restricted nullcone via the actual
matrix entries. Pullback along Hom.pullN is scheme-theoretic.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.PhaseTwo.AC CharTwo.AstraSprint.Lines
open SO (Index End)
set_option autoImplicit false
set_option maxHeartbeats 970000
set_option synthInstance.maxHeartbeats 150000
attribute [local instance] special_finite
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {n r : ℕ} {alt : Bool} [CharP K 2]

abbrev coneMap (K : Type) [Field K] [CharP K 2] (n : ℕ) (alt : Bool) :
    Poly K n alt →ₐ[K] (special K n alt).Cone :=
  (natural K n alt).matrixToCone (basis K n alt)

theorem coneMap_surjective (K : Type) [Field K] [CharP K 2] (n : ℕ) (alt : Bool) :
    Function.Surjective (coneMap K n alt) :=
  (special K n alt).polyD.restrict_surjective.comp
    ((natural_faithful K n alt).tangent_surjective (basis K n alt))

theorem Full.cone_image (h : Full K n alt) (T : End n alt K) :
    (∃ p : (special K n alt).Cone →ₐ[K] K,
      (natural K n alt).coneMatrix (basis K n alt) p = T) ↔ SO.OnLocus n T := by
  rw [(natural_faithful K n alt).cone_image,h.tangent]
  refine ⟨fun ⟨ht,hs⟩ => ⟨ht,hs,?_⟩,fun ht => ⟨ht.1,ht.2.1⟩⟩
  obtain ⟨P,v,_,_,rfl⟩ := (SO.lie_coordinates _).mp ht
  exact SO.top_rank K hs

variable [IsAlgClosed K]

theorem Full.ker (h : Full K n alt) :
    RingHom.ker (coneMap K n alt) = SO.matrixIdeal K n n alt := by
  ext p
  simp only [SO.matrixIdeal,Ideal.mem_iInf,RingHom.mem_ker]
  constructor
  · intro hp T ht
    obtain ⟨x,rfl⟩ := (h.cone_image T).mpr ht
    rw [← matrixToCone_apply,AlgHom.comp_apply,show (natural K n alt).matrixToCone
      (basis K n alt) p = 0 from hp,map_zero]
  intro hp
  apply cone_ext (G := special K n alt)
  intro x
  rw [map_zero,← AlgHom.comp_apply,coneMap,matrixToCone_apply]
  exact hp _ ((h.cone_image _).mp ⟨_,rfl⟩)

def Full.ordinary (h : Full K n alt) :
    SO.Ordinary K n n alt ≃ₐ[K] (special K n alt).Cone :=
  (Ideal.quotientEquivAlgOfEq K h.ker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (coneMap_surjective K n alt))

theorem Full.ordinary_mk (h : Full K n alt) (p : Poly K n alt) :
    h.ordinary (Ideal.Quotient.mk _ p) = coneMap K n alt p := by
  rw [Full.ordinary,AlgEquiv.trans_apply,Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]

def rankIdeal (K : Type) [Field K] [CharP K 2] (n r : ℕ) (alt : Bool) :
    Ideal (special K n alt).Cone := Ideal.map (coneMap K n alt) (SO.matrixIdeal K n r alt)

theorem Full.rank_comap (h : Full K n alt) (hr : r ≤ n) :
    Ideal.comap (coneMap K n alt) (rankIdeal K n r alt) = SO.matrixIdeal K n r alt := by
  rw [rankIdeal,Ideal.comap_map_of_surjective' _ (coneMap_surjective K n alt),h.ker]
  apply sup_eq_left.mpr
  intro p hp
  simp only [SO.matrixIdeal,Ideal.mem_iInf,RingHom.mem_ker] at hp ⊢
  exact fun T ht => hp T ⟨ht.1,ht.2.1,ht.2.2.trans hr⟩

theorem Full.rank_quotient (h : Full K n alt) (hr : r ≤ n) :
    Nonempty (SO.Ordinary K n r alt ≃ₐ[K] ((special K n alt).Cone ⧸ rankIdeal K n r alt)) := by
  let q := Ideal.Quotient.mkₐ K (rankIdeal K n r alt)
  let f := q.comp (coneMap K n alt)
  have hf : Function.Surjective f :=
    (Ideal.Quotient.mkₐ_surjective K _).comp (coneMap_surjective K n alt)
  have he : RingHom.ker f = SO.matrixIdeal K n r alt := by
    rw [← h.rank_comap hr]
    exact Ideal.ext fun _ => Ideal.Quotient.eq_zero_iff_mem
  exact ⟨(Ideal.quotientEquivAlgOfEq K he.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hf)⟩

variable [Algebra.FiniteType K A]

omit [IsAlgClosed K] in
theorem pullN_matrix (π : G.Hom (special K n alt)) :
    π.pullN.comp (coneMap K n alt) =
    evalMatrix ((toMatrix (π.point (Small.generic G))).map (DualTest.slope K G.Cone)) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i,j⟩
  rw [AlgHom.comp_apply,coneMap,matrixToCone_X,natural_entry,Hom.pullN_restrict,
    Hom.pullQ_linearJet,evalMatrix_X]
  exact (LinearMap.congr_fun (DualTest.point_slope (G.vector_derives G.polyD.restrict))
    (π.pull ((inclusion K n alt).pull (entry K n alt i j)))).symm

omit [IsAlgClosed K] in
theorem pullN_projected (π : G.Hom (special K n alt)) (r : ℕ) :
    Ideal.map π.pullN (rankIdeal K n r alt) = projectedIdeal π r := by
  rw [rankIdeal,Ideal.map_mapₐ,pullN_matrix]
  rfl

theorem preimage_eq (red : G.Reductive) (V : Small.Family G n alt) (r : ℕ) :
    Ideal.map (projection red V).pullN (rankIdeal K n r alt) =
      Small.preimageIdeal red V r := by
  rw [pullN_projected,projectedIdeal_eq]

#print axioms Full.ordinary
#print axioms Full.rank_quotient
#print axioms pullN_matrix
#print axioms preimage_eq
end
end PhaseTwo.ManuscriptLate.SpinComparison
