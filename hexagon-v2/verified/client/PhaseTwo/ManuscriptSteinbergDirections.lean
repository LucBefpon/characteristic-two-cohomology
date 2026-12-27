import PhaseTwo.ManuscriptSteinbergIdeal
import PhaseTwo.ManuscriptEarlyFormsCell
import PhaseTwo.SplitOpenRegular

/-! # Tangent directions of a translated conjugation family in arbitrary characteristic -/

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

namespace Density

def directions (T : G.Torus r) (t : TorusPoints K r) : AddSubmonoid G.lie where
  carrier := {v | ∃ (x y : G.lie) (f : K → G.Point K),
    HasVelocity f x ∧ HasVelocity (fun z => (f z)⁻¹) (-x) ∧
    Along T.τ.range y ∧ x+y+localAd (T.τ t) (-x) = v}
  zero_mem' := by
    refine ⟨0,0,_,HasVelocity.one G,?_,Along.zero T.τ.range.one_mem,by simp⟩
    simp only [inv_one,neg_zero]
    exact HasVelocity.one G
  add_mem' := by
    rintro _ _ ⟨x,y,f,hf,hi,hy,rfl⟩ ⟨x',y',g,hg,hj,hy',rfl⟩
    refine ⟨x+x',y+y',_,hf.mul hg,?_,hy.add hy' (fun _ h _ k => T.τ.range.mul_mem h k),?_⟩
    · simp only [mul_inv_rev,neg_add_rev]
      exact hj.mul hi
    simp only [neg_add,map_add]
    abel

theorem zero_weight (T : G.Torus r) (t : TorusPoints K r) (h : T.SelfCentralizing)
    {x : G.lie} (hx : T.Weight 0 x) : x ∈ directions T t := by
  refine ⟨0,x,_,HasVelocity.one G,?_,⟨_,T.line_velocity (h _ hx),fun _ => ⟨_,rfl⟩⟩,by simp⟩
  simp only [inv_one,neg_zero]
  exact HasVelocity.one G

theorem nonzero_weight [Infinite K] (g : Geometry d) {a : F.P} (ha : a ∈ d.signedRoots)
    {t : TorusPoints K F.rank} (ht : (character a t : K) ≠ 1)
    {x : G.lie} (hx : F.T.Weight a x) : x ∈ directions F.T t := by
  obtain ⟨p,hp⟩ := g.lift ha hx
  let c := (1 - (character a t : K))⁻¹
  refine ⟨c • x,0,fun z => p.u (c*z),?_,?_,Along.zero F.T.τ.range.one_mem,?_⟩
  · rw [← hp]
    exact Parameter.velocity p c
  · simp only [Parameter.inv,← neg_mul,← neg_smul,← hp]
    exact Parameter.velocity p (-c)
  rw [add_zero,map_neg,map_smul,hx t,← sub_eq_add_neg,← smul_sub,
    show x - (character a t : K) • x = (1 - (character a t : K)) • x by rw [sub_smul,one_smul]]
  exact inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm ht)) x


end Density

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
