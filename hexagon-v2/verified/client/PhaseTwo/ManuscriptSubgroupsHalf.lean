import PhaseTwo.ManuscriptSubgroupsSpace

/-! # Corollary 10.3, the upper half as a smooth connected subgroup -/
namespace PhaseTwo.ManuscriptSubgroups
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice PhaseTwo.Manuscript.Forms PhaseTwo.ManuscriptSpringer
open PhaseTwo.ManuscriptPicard.Unipotent
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] [Field L] [Algebra K L] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r p : ℕ} {T : G.Torus r} {η : F.Y}

theorem lift_units {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    {f : R →ₐ[K] S} (hf : Function.Surjective f)
    (hs : ∀ x y, f x = 0 → f y = 0 → x*y = 0) (s : Sˣ) :
    ∃ r : Rˣ, Units.map f.toRingHom.toMonoidHom r = s := by
  obtain ⟨a,ha⟩ := hf (s : S)
  obtain ⟨b,hb⟩ := hf (↑s⁻¹ : S)
  have hz : f (1 - a*b) = 0 := by rw [map_sub,map_one,map_mul,ha,hb,Units.mul_inv,sub_self]
  have hn : IsNilpotent (1 - a*b) := ⟨2,by rw [sq];exact hs _ _ hz hz⟩
  have hu : IsUnit (a*b) := by simpa only [sub_sub_cancel] using hn.isUnit_one_sub
  exact ⟨(isUnit_of_mul_isUnit_left hu).unit,Units.ext ha⟩

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem smooth_half (h : Space (Hull.scheme (F.T.rising η))) :
    SmoothConnected (Hull.scheme (F.T.half η)) := by
  let U := F.T.rising η
  let H := F.T.half η
  refine ⟨?_, Hull.geometric H (F.T.half_connected η)⟩
  intro R S _ _ _ _ f hf hs g
  let b : (Hull.scheme H).Point S := ⟨g⟩
  obtain ⟨⟨t,u⟩,he,_⟩ := Torus.unique_product (T := F.T) (η := η) (H := H) rfl
    (show (Hull.incl H).point b ∈ _ from ⟨b,rfl⟩)
  choose y hy using fun i => lift_units hf hs (t i)
  obtain ⟨a,ha⟩ := h.smooth f hf hs u.eval
  let v : (Hull.scheme U).Point R := ⟨a⟩
  let z := F.T.splitMap.hom R y * (Hull.incl U).point v
  have hm : InSubgroup F.T.τ.range (F.T.splitMap.hom R y) := by
    rw [← Hull.points,← F.T.splitMap_range]
    exact ⟨y,rfl⟩
  have ht : InSubgroup H (F.T.splitMap.hom R y) := fun a ha => hm a
    (fun _ h => ha _ (F.T.torus_half _ h))
  have hu : InSubgroup H ((Hull.incl U).point v) := fun a ha => Hull.in_subgroup _ v a
    (fun _ h => ha _ (F.T.rising_half _ h))
  have hz : InSubgroup H z := ht.mul hu
  refine ⟨(Hull.lift H hz).eval,?_⟩
  suffices Point.extend f (Hull.lift H hz) = b from congrArg Point.eval this
  apply Hull.point_inj H
  change Point.extend f z = _
  rw [show z = _ from rfl,map_mul,F.T.splitMap.natural,funext hy,
    show Point.extend f ((Hull.incl U).point v) = (Hull.incl U).point u from
      congrArg (Hull.incl U).point (show Point.extend f v = u from Point.ext ha)]
  exact he

theorem smooth [IsDomain A] (g : Geometry d) :
    SmoothConnected (Hull.scheme (F.T.half d.twiceRho)) :=
  smooth_half (space g)

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem normalizes (d : F.Data) :
    Normalizes (Hull.incl (F.T.rising d.twiceRho)) (Hull.incl (F.T.half d.twiceRho)) := by
  intro L _ _ _ b u
  apply (Hull.points _ _).mpr
  intro z hz
  apply (Hull.in_subgroup _ u).conjugation (Hull.in_subgroup _ b)
  intro h hh x hx
  apply hz
  change h⁻¹ * x * h ∈ F.T.rising d.twiceRho
  simpa only [inv_inv] using stable_half (F := F) ((F.T.half _).inv_mem hh) hx

end
end PhaseTwo.ManuscriptSubgroups
