import PhaseTwo.ManuscriptBoundRootDetect

/-! # Corollary 10.3, lifting the torus coordinates of a local point -/
namespace PhaseTwo.ManuscriptBound
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol PhaseTwo.Manuscript.Forms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r : ℕ} {T : G.Torus r} {H : Subgroup (G.Point K)}

variable {R : Type} [CommRing R] [Algebra K R] [Infinite K] {e : R →ₐ[K] K}
  {x : G.Point R} {v : G.lie}

theorem toral_zero (hv : v ∈ subgroupLie T.τ.range)
    (hz : ∀ i, v.val.lin (T.coordinate i) = 0) : v = 0 := by
  apply Subtype.ext
  apply Dual.ext
  intro a
  apply RationalPath.Leading.vanish (T.line_velocity hv a)
  intro t
  have he : T.line v t = 1 := by
    funext i
    simp [Torus.line,hz,RationalPath.unitLine]
  change (T.τ (T.line v t)).eval a - G.ε a = 0
  rw [he,map_one,Point.one_eval,Algebra.algebraMap_self_apply,sub_self]

theorem toral_lift (T : G.Torus r) (hn : IsNilpotent (RingHom.ker e))
    (hx : Point.extend e x = 1) :
    ∃ y : G.Point R, Point.extend e y = 1 ∧ InSubgroup T.τ.range y ∧
      ∀ i, y.eval (T.coordinate i) = x.eval (T.coordinate i) := by
  have he (i) : e (x.eval (T.coordinate i)) = 1 :=
    (at_identity hx _).trans (T.origin (T.coordinate_eval i 1))
  have hu (i) : IsUnit (x.eval (T.coordinate i)) := by
    obtain ⟨n,hn⟩ := hn
    have hi : x.eval (T.coordinate i) - 1 ∈ RingHom.ker e := by
      rw [RingHom.mem_ker,map_sub,map_one,he,sub_self]
    have hz := Ideal.pow_mem_pow hi n
    rw [hn] at hz
    have hn' : IsNilpotent (x.eval (T.coordinate i) - 1) := ⟨n,hz⟩
    simpa only [sub_add_cancel] using hn'.isUnit_add_one
  let z : Fin r → Rˣ := fun i => (hu i).unit
  let y := T.splitMap.hom R z
  have hy : InSubgroup T.τ.range y := by
    rw [← Hull.points,← T.splitMap_range]
    exact ⟨z,rfl⟩
  refine ⟨y,?_,hy,fun i => ?_⟩
  · have hz : (fun i => Units.map e.toRingHom.toMonoidHom (z i)) = 1 :=
      funext fun i => Units.ext (he i)
    rw [show y = _ from rfl,T.splitMap.natural,hz,map_one]
  obtain ⟨a,ha⟩ := T.splitMap_closed.coordinate i
  have h : y.eval (T.coordinate i) = y.eval a := by
    apply hy.equal
    rintro _ ⟨t,rfl⟩
    rw [T.coordinate_eval,← T.splitMap_ground,ha]
  exact h.trans (ha R z)

theorem toral_dense [Algebra.FiniteType K A] (hc : G.Connected (H : Set (G.Point K)))
    (ht : T.τ.range ≤ H) (hv : subgroupLie H ≤ subgroupLie T.τ.range) : H ≤ T.τ.range := by
  intro g hg
  apply T.closed.test
  intro z hz
  refine Tests.vanish ?_ hc _ hg
  intro R _ _ e hn p hp hs hq
  obtain ⟨x,hx,hm,he⟩ := toral_lift T hn hp
  refine ⟨x,hx,fun a ha => hm a (fun t h => ha _ (ht h)),hm _ hz,?_⟩
  intro L hL hf
  obtain ⟨v,hv'⟩ := hL.derives hp
  apply hv'.zero_of_surjective hq
  apply toral_zero (hv (hv'.inside hs))
  intro i
  rw [← hv'.value,← he,hf]

end
end PhaseTwo.ManuscriptBound
