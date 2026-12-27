import PhaseTwo.ManuscriptSteinbergCoordinates

/-! # Density of the product of all negative root groups, the torus and all positive root groups -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

open CharTwo.Symbol
namespace BigCell

def lower (d : F.Data) : Submonoid (G.Point K) :=
  Submonoid.closure {g | ∃ a ∈ d.roots, ∃ q : F.Parameter (-a), ∃ z, q.u z = g}

theorem lower_parameter (d : F.Data) {a : F.P} (ha : a ∈ d.roots)
    (q : F.Parameter (-a)) (z : K) : q.u z ∈ lower d :=
  Submonoid.subset_closure ⟨a,ha,q,z,rfl⟩

def walks (d : F.Data) : AddSubmonoid G.lie where
  carrier := {v | ∃ x y z : G.lie, Along (lower d) x ∧ Along F.T.τ.range y ∧
    Along (upper d) z ∧ x+y+z = v}
  zero_mem' := ⟨0,0,0,Along.zero (lower d).one_mem,Along.zero F.T.τ.range.one_mem,
    Along.zero (upper d).one_mem,by simp⟩
  add_mem' := by
    rintro _ _ ⟨x,y,z,hx,hy,hz,rfl⟩ ⟨x',y',z',hx',hy',hz',rfl⟩
    refine ⟨_,_,_,hx.add hx' (fun _ h _ k => (lower d).mul_mem h k),
      hy.add hy' (fun _ h _ k => F.T.τ.range.mul_mem h k),
      hz.add hz' (fun _ h _ k => (upper d).mul_mem h k),?_⟩
    rw [add_add_add_comm x x' y y',add_add_add_comm]

variable [Infinite K] [Algebra.FiniteType K A]

theorem all (g : Geometry d) (x : G.lie) : x ∈ walks d := by
  obtain ⟨S,u,hu,rfl⟩ := ad_expansion F.T x
  refine AddSubmonoid.sum_mem _ fun i hi => ?_
  obtain ⟨hw,hn⟩ := hu i hi
  by_cases h0 : i = 0
  · subst i
    exact ⟨0,u 0,0,Along.zero (lower d).one_mem,
      ⟨_,F.T.line_velocity (g.central _ hw),fun _ => ⟨_,rfl⟩⟩,
      Along.zero (upper d).one_mem,by simp⟩
  have hs := g.support i h0 _ hn hw
  obtain ⟨q,hq⟩ := g.lift ((d.mem_signedRoots _).mpr hs) hw
  have he : HasVelocity (fun z => q.u z) (u i) := by
    simpa only [one_smul,one_mul,hq] using Parameter.velocity q 1
  rcases hs with ha|ha
  · exact ⟨0,0,_,Along.zero (lower d).one_mem,Along.zero F.T.τ.range.one_mem,
      ⟨_,he,upper_parameter d ha q⟩,by simp⟩
  refine ⟨_,0,0,⟨_,he,?_⟩,Along.zero F.T.τ.range.one_mem,Along.zero (upper d).one_mem,by simp⟩
  intro z
  generalize h : -i = a at ha
  have e : i = -a := by rw [← h,neg_neg]
  subst i
  exact lower_parameter d ha q z

theorem dense [IsDomain A] (g : Geometry d) {x : A}
    (hx : ∀ u ∈ lower d, ∀ t, ∀ v ∈ upper d, (u * F.T.τ t * v).eval x = 0) :
    x = 0 := by
  let S := {a : G.Point K | ∃ u ∈ lower d, ∃ t, ∃ v ∈ upper d, u * F.T.τ t * v = a}
  have hs (w : G.lie) : Along S w := by
    obtain ⟨x,y,z,⟨_,hx,hf⟩,⟨_,hy,ht⟩,⟨_,hz,hk⟩,rfl⟩ := all g w
    refine ⟨_,(hx.mul hy).mul hz,fun t => ?_⟩
    obtain ⟨u,hu⟩ := ht t
    exact ⟨_,hf t,u,_,hk t,by rw [hu]⟩
  apply PhaseTwo.Manuscript.Forms.dense hs
  rintro _ ⟨u,hu,t,v,hv,rfl⟩
  exact hx u hu t v hv


end BigCell

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
