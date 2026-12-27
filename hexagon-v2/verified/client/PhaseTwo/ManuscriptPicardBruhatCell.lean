import PhaseTwo.ManuscriptPicardBruhatWall

/-!
# Stability of the union of double cosets under simple reflection representatives

The two signs give the two possible neighboring cosets. The negative
case uses the signed Gauss identity.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace Bruhat

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.ManuscriptSpringer

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P}
    {η θ : F.Y} {x y n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    {i : d.roots}

def Cell (d : F.Data) (x : G.Point K) : Prop :=
  ∃ b ∈ F.T.half d.twiceRho, ∃ n : G.Point K, ∃ w : F.P ≃ₗ[ℤ] F.P,
    F.Implements n w.toLinearMap ∧ ∃ c ∈ F.T.half d.twiceRho, x = b * n * c

theorem cell_one (d : F.Data) : Cell d 1 :=
  ⟨1,(F.T.half _).one_mem,1,LinearEquiv.refl ℤ _,Implements.one,1,
    (F.T.half _).one_mem,by rw [one_mul,one_mul]⟩

theorem Cell.right (hx : Cell d x) (hy : y ∈ F.T.half d.twiceRho) : Cell d (x * y) := by
  obtain ⟨b,hb,n,w,hn,c,hc,rfl⟩ := hx
  exact ⟨b,hb,n,w,hn,_,(F.T.half _).mul_mem hc hy,mul_assoc _ _ _⟩

variable [IsAlgClosed K]

theorem moved_parameter (g : Geometry d) (q : F.Parameter a)
    (hn : F.Implements n w.toLinearMap) (ha : w a ∈ d.roots) (s : K) :
    n * q.u s * n⁻¹ ∈ F.T.half d.twiceRho := by
  rw [← q.moved_at]
  exact F.T.rising_half _ (root_mem
    ((q.moved_scaled n hn).parameter g.support g.reduced (g.positive ha))
    (g.support.positive _ ha) s)

theorem Cell.step [Algebra.FiniteType K A] (g : Geometry d) (hr : d.RootRank)
    (c : OppositeCharts d) (hi : i.val ∈ simpleRoots d.roots) (r : Pin d i.val)
    (hx : Cell d x) : Cell d (x*r.n) := by
  obtain ⟨b,hb,n,w,hn,u,hu,rfl⟩ := hx
  obtain ⟨s,z,hz,he⟩ := simple_right g hr c hi r hu
  rw [mul_assoc,he,←mul_assoc]
  apply Cell.right _ hz
  let e : F.P ≃ₗ[ℤ] F.P := LinearEquiv.ofLinearMap (d.rootReflection i.val) (d.rootReflection i.val)
    (d.reflection_involution _ i.property) (d.reflection_involution _ i.property)
  have hn' : F.Implements (n * r.n) (e.trans w).toLinearMap := hn.mul r.implements
  by_cases hs : s = 0
  · rw [hs,r.plus.zero,one_mul]
    exact ⟨b,hb,n * r.n,_,hn',1,(F.T.half _).one_mem,by rw [mul_one,mul_assoc]⟩
  rcases (d.mem_signedRoots _).mp (moved_signed g hn (g.positive i.property)) with h|h
  · have hm := moved_parameter g r.plus hn h s
    refine ⟨_,(F.T.half _).mul_mem hb hm,n*r.n,_,hn',1,(F.T.half _).one_mem,?_⟩
    simp only [mul_one,mul_assoc,inv_mul_cancel_left]
  · obtain ⟨t,k,hk,he'⟩ := cross g i.property r hs
    have hm := moved_parameter g r.minus hn (by rw [map_neg];exact h) t
    refine ⟨_,(F.T.half _).mul_mem hb hm,n,w,hn,k,hk,?_⟩
    rw [he']
    simp only [mul_assoc,inv_mul_cancel_left]

end Bruhat

end PhaseTwo.ManuscriptPicard.Unipotent
