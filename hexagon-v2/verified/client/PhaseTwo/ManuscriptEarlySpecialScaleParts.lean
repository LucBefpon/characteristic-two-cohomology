import PhaseTwo.ManuscriptEarlySpecialScaleParity

/-! # Parity decomposition and exactness on the quotient by an orbit ideal -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Spin
open PhaseTwo.Manuscript.Hull
variable {s : ℕ} (h : 2*s = n+1)

def parts : Subalgebra K (Cup K n) where
  carrier := {z | ∃ x ∈ even K n, ∃ y ∈ odd K h, x+y=z}
  algebraMap_mem' c := ⟨_,(even K n).algebraMap_mem c,_,(odd K h).zero_mem,add_zero _⟩
  one_mem' := ⟨_,(even K n).one_mem,_,(odd K h).zero_mem,add_zero _⟩
  zero_mem' := ⟨_,(even K n).zero_mem,_,(odd K h).zero_mem,add_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,y,hy,rfl⟩ ⟨z,hz,w,hw,rfl⟩
    exact ⟨_,(even K n).add_mem hx hz,_,(odd K h).add_mem hy hw,add_add_add_comm _ _ _ _⟩
  mul_mem' := by
    rintro _ _ ⟨x,hx,y,hy,rfl⟩ ⟨z,hz,w,hw,rfl⟩
    exact ⟨_,(even K n).add_mem ((even K n).mul_mem hx hz) (odd_odd K h hy hw),_,
      (odd K h).add_mem (even_odd K h hx hw) (even_odd K h hz hy),by ring⟩

include h in
theorem scale_parts (z : Cup K n) :
    ∃ x : N K n, ∃ y : Cup K n, ScalarWeight (onCup K n) s y ∧ sq K n x + y = z := by
  have he : parts K h = ⊤ := by
    refine generated K h (fun w => ?_) (fun σ => ?_)
    · exact ⟨sq K n w,⟨w,rfl⟩,_,(odd K h).zero_mem,add_zero _⟩
    exact ⟨_,(even K n).zero_mem,shifted K h σ,Submodule.subset_span ⟨σ,rfl⟩,zero_add _⟩
  obtain ⟨_,⟨w,rfl⟩,y,hy,hz⟩ := (show z ∈ parts K h by rw [he];trivial)
  exact ⟨w,y,scale_odd K h hy,hz⟩

variable {B : Type} [CommRing B] [Algebra K B] {X : (group K n).AlgebraAction B}
    {f : Cup K n →ₐ[K] B} (he : PointEquivariant (onCup K n) X f)

include he in
theorem scale_image {k : ℕ} {z : Cup K n} (hz : ScalarWeight (onCup K n) k z) :
    ScalarWeight X k (f z) := by
  apply hz.push
  exact equivariant_of_points ((group K n).separating_of_smooth (reductive K n).smooth)
    fun g x => (he g x).symm

include he h in
theorem scale_quotient (hf : Function.Surjective f) (z : B) :
    z ∈ centralFixed X ↔ ∃ x, f (sq K n x) = z := by
  constructor
  · intro hz
    obtain ⟨u,rfl⟩ := hf z
    obtain ⟨x,y,hy,hz'⟩ := scale_parts K h u
    rw [← hz',map_add] at hz ⊢
    have hx : f (sq K n x) ∈ centralFixed X := scale_image K he (scale_sq K x)
    have hv : f y ∈ centralFixed X := by
      simpa only [add_sub_cancel_left] using (centralFixed X).sub_mem hz hx
    have hn : ¬ n+1 ∣ s := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hz'' := (scale_image K he hy).disjoint hn hv
    exact ⟨x,by rw [hz'',add_zero]⟩
  rintro ⟨x,rfl⟩
  exact scale_image K he (scale_sq K x)

end
end PhaseTwo.Manuscript.Special
