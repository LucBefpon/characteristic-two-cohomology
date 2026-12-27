import PhaseTwo.ManuscriptPicardUSplit

/-!
# From generation by unipotents to polynomial paths

The split unipotent radical supplies paths to all geometric points
of p-power order. Generation by these points gives paths on the
whole covering group for the determinant and cocycle arguments.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L E A B C R T : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

open Path

def Generated (p : ℕ) (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L] : Prop :=
  Subgroup.closure {x : G.Point L | Power p x} = ⊤

theorem SplitBorel.path_to [IsAlgClosed L] (d : SplitBorel p G E)
    (x : G.Point L) (hx : Power p x) :
    ∃ y : G.Point L[X], Point.extend (ev K (0:L)) y = 1 ∧ Point.extend (ev K (1:L)) y = x := by
  obtain ⟨B,C,_,_,_,_,H,N,i,j,b⟩ := d
  let x' := (G.restrictPoint E L).symm x
  have hx' : Power p x' := by
    obtain ⟨n,hn⟩ := hx
    exact ⟨n,by rw [show x' = _ from rfl,← map_pow,hn,map_one]⟩
  obtain ⟨g,u,hu⟩ := b.upper.exhaust L x' hx'
  obtain ⟨s⟩ := b.upper.space.shrink
  let y := fixed g * i.point (s.move u) * (fixed g)⁻¹
  have hz : Point.extend (ev E (0:L)) y = 1 := by
    rw [show y = _ from rfl,map_mul,map_mul,map_inv,ev_fixed,(s.mapped i u).1,
      mul_one,mul_inv_cancel]
  have ho : Point.extend (ev E (1:L)) y = x' := by
    rw [show y = _ from rfl,map_mul,map_mul,map_inv,ev_fixed,(s.mapped i u).2,hu]
  refine ⟨G.restrictPoint E _ y,?_,?_⟩
  · have he := congrArg (G.restrictPoint E L) hz
    rw [G.restrictPoint_natural,map_one] at he
    exact he
  have he := congrArg (G.restrictPoint E L) ho
  rw [G.restrictPoint_natural,show x' = _ from rfl,MulEquiv.apply_symm_apply] at he
  exact he

theorem SplitBorel.paths [IsAlgClosed L] (d : SplitBorel p G E) (hg : Generated p G L) :
    Paths (G.extendField L) := by
  have h (x : G.Point L) :
      ∃ y : G.Point L[X], Point.extend (ev K (0:L)) y = 1 ∧ Point.extend (ev K (1:L)) y = x := by
    have hx : x ∈ Subgroup.closure {x : G.Point L | Power p x} := by rw [hg]; trivial
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact d.path_to x hx
    | one => exact ⟨1,map_one _,map_one _⟩
    | inv x _ ih =>
      obtain ⟨y,hy,rfl⟩ := ih
      exact ⟨y⁻¹,by rw [map_inv,hy,inv_one],map_inv _ _⟩
    | mul x x' _ _ ih ih' =>
      obtain ⟨y,hy,rfl⟩ := ih
      obtain ⟨z,hz,rfl⟩ := ih'
      exact ⟨y*z,by rw [map_mul,hy,hz,one_mul],map_mul _ _ _⟩
  intro x
  obtain ⟨y,hz,ho⟩ := h (G.restrictPoint L L x)
  refine ⟨(G.restrictPoint L L[X]).symm y,?_,?_⟩
  · apply (G.restrictPoint L L).injective
    rw [G.restrictPoint_natural,MulEquiv.apply_symm_apply,map_one]
    exact hz
  apply (G.restrictPoint L L).injective
  rw [G.restrictPoint_natural,MulEquiv.apply_symm_apply]
  exact ho

end PhaseTwo.ManuscriptPicard.Unipotent
