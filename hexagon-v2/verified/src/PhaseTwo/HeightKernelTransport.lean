import PhaseTwo.ABComplementGeometric

/-! # Transport of a Levi inclusion around a square of scheme isomorphisms -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {L : AffineGroup K A} {G : AffineGroup K B}
    {X : G.AlgebraAction C} {Y : L.AlgebraAction D} {ι : L.Hom G}
    {F : L.Flag} {d : F.Data}
open CharTwo.AstraSprint.Levi
open scoped TensorProduct
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {E : Type} [Field E] [Algebra K E] [CharP E 2]


variable [IsAlgClosed K] [Algebra.FiniteType K C] [Algebra.FiniteType K D]
    {H : AffineGroup K C} {J : AffineGroup K D} {j : H.Hom J}

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] [Algebra.FiniteType K C] in
theorem levi_transport (rL : L.Reductive) (rH : H.Reductive) (rJ : J.Reductive)
    (u : L.Isomorphism H) (v : G.Isomorphism J)
    (he : v.hom.comp ι = j.comp u.hom) (hj : IsLevi j) : IsLevi ι := by
  have hc : ι.ClosedImmersion := by
    intro a
    obtain ⟨b,hb⟩ := hj.1 (u.inv.pull a)
    refine ⟨v.hom.pull b,?_⟩
    change (v.hom.comp ι).pull b = _
    rw [he]
    change u.hom.pull (j.pull b) = _
    rw [hb]
    change (u.inv.comp u.hom).pull a = _
    rw [u.left]
    rfl
  have hv (x : L.Point K) : v.hom.point (ι.point x) = j.point (u.hom.point x) := by
    change (v.hom.comp ι).point x = (j.comp u.hom).point x
    rw [he]
  obtain ⟨_,r,T,hT⟩ := (ABComplement.levi_iff_centralizer rH rJ).mp hj
  apply isLevi_of_centralizer rL hc (v.reverse.moveTorus T)
  apply Subgroup.ext
  intro x
  have hm : x ∈ (ι.point (R := K)).range ↔ v.hom.point x ∈ (j.point (R := K)).range := by
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨_,(hv y).symm⟩
    rintro ⟨y,hy⟩
    refine ⟨u.inv.point y,(v.points K).injective ?_⟩
    change v.hom.point (ι.point (u.inv.point y)) = v.hom.point x
    rw [hv,u.hom_point,hy]
  rw [hm,hT,Subgroup.mem_centralizer_iff,Subgroup.mem_centralizer_iff]
  constructor
  · rintro h _ ⟨t,rfl⟩
    apply (v.points K).injective
    change v.hom.point (v.inv.point (T.τ t) * x) = v.hom.point (x * v.inv.point (T.τ t))
    rw [map_mul,map_mul,v.hom_point]
    exact h _ ⟨t,rfl⟩
  rintro h _ ⟨t,rfl⟩
  have hh : v.inv.point (T.τ t) * x = x * v.inv.point (T.τ t) := h _ ⟨t,rfl⟩
  simpa only [map_mul,v.hom_point] using congrArg v.hom.point hh


end
end PhaseTwo.HeightKernel
