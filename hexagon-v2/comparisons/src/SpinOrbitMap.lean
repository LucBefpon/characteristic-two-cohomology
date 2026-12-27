import SpinQuadraticRank

/-!
# The reference orbit and its inverse image under the differential
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}
open CharTwo.AffineGroup.Representation CharTwo.PhaseTwo.AC CharTwo.AstraSprint.Lines
open CharTwo.ExtensionA204.ConcreteExamples
open PhaseTwo.ManuscriptLate.Spin (parameter Cover equation incl t Double)
open BaseChange (along)
attribute [local instance] special_finite
variable {r : ℕ} [CharP K 2] {π : G.Hom (special K n alt)} {a : Axis π}

open DerivedCover
open CharTwo.Extension.Rigidity
variable [IsAlgClosed K] [Algebra.FiniteType K A]
variable (red : G.Reductive) (redS : (special K n alt).Reductive) (hπ : CentralIsogeny π)
  (p : G.Cone →ₐ[K] K)
  (href : (natural K n alt).coneMatrix (basis K n alt) (p.comp π.pullN) =
    SO.reference alt n r K)

include href redS in
omit [IsAlgClosed K] in
theorem orbit_eval (g : G.Point K) (b : Poly K n alt) :
    g.eval ((G.coneAction red.smooth).orbitAt p (π.pullN (coneMap K n alt b))) =
      evalMatrix (toMatrix (π.point g) * SO.reference alt n r K * toMatrix (π.point g⁻¹)) b := by
  have he : (g.eval.comp ((G.coneAction red.smooth).orbitAt p)).comp
      (π.pullN.comp (coneMap K n alt)) =
      evalMatrix (toMatrix (π.point g) * SO.reference alt n r K * toMatrix (π.point g⁻¹)) := by
    rw [AlgebraAction.orbitAt_comp]
    change ((G.coneAction red.smooth).point p g⁻¹).comp _ = _
    have h := Hom.cone_over red.smooth π redS.smooth p g⁻¹
    rw [← AlgHom.comp_assoc,h,coneMap,matrixToCone_apply,coneMatrix_conjugate,natural_point,href]
    have hinv : (toMatrix (π.point g⁻¹))⁻¹ = toMatrix (π.point g) :=
      Matrix.inv_eq_right_inv (by rw [← map_mul,← map_mul,inv_mul_cancel,map_one,map_one])
    rw [hinv]
  exact DFunLike.congr_fun he b

include href redS hπ in
theorem orbit_below (h : Full K n alt) (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r)
    (u : (special K n alt).Cone) :
    (G.coneAction red.smooth).orbitAt p (π.pullN u) = 0 ↔ u ∈ rankIdeal K n r alt := by
  obtain ⟨b,rfl⟩ := coneMap_surjective K n alt u
  have hm : coneMap K n alt b ∈ rankIdeal K n r alt ↔
      ∀ T, SO.Conjugate (SO.reference alt n r K) T → evalMatrix (K := K) T b = 0 := by
    rw [← SO.orbit_closure hl hr he]
    change b ∈ Ideal.comap (coneMap K n alt) (rankIdeal K n r alt) ↔ _
    rw [h.rank_comap hr]
    simp only [SO.matrixIdeal,Ideal.mem_iInf,RingHom.mem_ker]
  rw [hm]
  constructor
  · intro hz T hT
    obtain ⟨P,hP,hT⟩ := hT
    obtain ⟨y,rfl⟩ := (field_range _).mpr hP
    obtain ⟨g,rfl⟩ := hπ.point_surjective y
    have e := congrArg g.eval hz
    rw [orbit_eval red redS p href g b,hT,mul_assoc,← map_mul,← map_mul,mul_inv_cancel,
      map_one,map_one,mul_one,map_zero] at e
    exact e
  intro hf
  apply G.separating_of_smooth red.smooth
  intro g
  rw [orbit_eval red redS p href g b,map_zero]
  exact hf _ ⟨toMatrix (π.point g),(field_range _).mp ⟨_,rfl⟩,by
    rw [mul_assoc (_ * _) _ _,← map_mul,← map_mul,inv_mul_cancel,map_one,map_one,mul_one]⟩

include href redS hπ in
theorem orbit_above (h : Full K n alt) (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r)
    (hi : Function.Injective (along π.pullN (rankIdeal K n r alt)))
    (hd : IsDomain (G.Cone ⧸ Ideal.map π.pullN (rankIdeal K n r alt))) :
    Ideal.map π.pullN (rankIdeal K n r alt) = Orbit.ideal (G.coneAction red.smooth) p := by
  let := red.domain
  let I := rankIdeal K n r alt
  let f := Ideal.Quotient.mkₐ K (I.map π.pullN)
  let W := (G.coneAction red.smooth).orbitAt p
  ext z
  obtain ⟨b,hb⟩ := ConeDescent.squares red hπ z
  change π.pullN b = z^2 at hb
  have hs (u : G.Cone) : f u ^ 2 = 0 ↔ f u = 0 :=
    ⟨eq_zero_of_pow_eq_zero,fun hu => by rw [hu];simp⟩
  have ht (u : G.Cone) : W u ^ 2 = 0 ↔ W u = 0 :=
    ⟨eq_zero_of_pow_eq_zero,fun hu => by rw [hu];simp⟩
  change z ∈ I.map π.pullN ↔ W z = 0
  have hh : z ∈ I.map π.pullN ↔ f z = 0 := Ideal.Quotient.eq_zero_iff_mem.symm
  rw [hh,← hs,← ht,← map_pow,← map_pow,← hb,orbit_below red redS hπ p href h hl hr he]
  change along π.pullN I (Ideal.Quotient.mkₐ K I b) = 0 ↔ b ∈ I
  rw [map_eq_zero_iff _ hi]
  exact Ideal.Quotient.eq_zero_iff_mem

#print axioms orbit_above

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
