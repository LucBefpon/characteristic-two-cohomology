import PhaseTwo.CoverTwistFunctor

/-! # Transport of morphisms and centrality on all test rings -/

namespace PhaseTwo.CoverTwist
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B C D R S : Type}
    [CommRing A] [Algebra L A] [CommRing B] [Algebra L B]
    [CommRing C] [Algebra L C] [CommRing D] [Algebra L D]
    [CommRing R] [Algebra L R] [CommRing S] [Algebra L S]
    {σ : L ≃ₐ[K] L}
    {X : AffineGroup L A} {Y : AffineGroup L B}
    {Z : AffineGroup L C} {W : AffineGroup L D}


namespace Transport
variable (u : Transport σ Y Z) (t : Transport σ X W)
    (π : Y.Hom X) {v : R ≃+* S}

theorem map_point_aux (hv : Semi σ v) (x : Y.Point R) :
    (⟨(u.points hv x).eval.comp (t.scalar.map u.scalar π.pull)⟩ : W.Point S) =
      t.points hv (π.point x) := by
  symm
  apply t.map_generic hv
  intro a
  rw [AlgHom.comp_apply,t.scalar.map_apply u.scalar,u.eval]
  rfl

def map : Z.Hom W where
  pull := t.scalar.map u.scalar π.pull
  product := by
    intro S _ _ x y
    let h := Turn.semi σ S
    obtain ⟨a,rfl⟩ := (u.points h).surjective x
    obtain ⟨b,rfl⟩ := (u.points h).surjective y
    rw [← map_mul,u.map_point_aux t π h,u.map_point_aux t π h,u.map_point_aux t π h,
      map_mul,map_mul]

theorem map_pull (a : A) : (u.map t π).pull (t.ring a) = u.ring (π.pull a) :=
  t.scalar.map_apply u.scalar π.pull a

theorem map_point (hv : Semi σ v) (x : Y.Point R) :
    (u.map t π).point (u.points hv x) = t.points hv (π.point x) :=
  u.map_point_aux t π hv x

theorem central (hπ : CentralIsogeny π) (S : Type) [CommRing S] [Algebra L S]
    (x : Z.Point S) (hx : (u.map t π).point x = 1) : x ∈ Subgroup.center (Z.Point S) := by
  let h := Turn.semi σ S
  obtain ⟨a,rfl⟩ := (u.points h).surjective x
  have ha : π.point a = 1 := (t.points h).injective (by rw [← u.map_point t, hx, map_one])
  have hc := hπ.central (Turn σ S) a ha
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨b,rfl⟩ := (u.points h).surjective y
  rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp hc b]

end Transport


end
end PhaseTwo.CoverTwist
