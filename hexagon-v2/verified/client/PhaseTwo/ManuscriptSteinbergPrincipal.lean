import PhaseTwo.ManuscriptSteinbergShift

/-! # The character on the big cell of a principal determinant -/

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

namespace BigCell

def Principal (d : F.Data) (a : F.P) (x : A) : Prop :=
  ∀ u ∈ lower d, ∀ t, ∀ v ∈ upper d, (u * F.T.τ t * v).eval x = (character a t : K)

def Realizes (d : F.Data) (a : F.P) : Prop := ∃ x, Principal d a x

theorem Principal.one {a : F.P} {x : A} (h : Principal d a x) :
    (1 : G.Point K).eval x = 1 := by
  simpa only [map_one,one_mul,mul_one,character_one,Units.val_one] using
    h 1 (lower d).one_mem 1 1 (upper d).one_mem

end BigCell

namespace Highest
variable [Infinite K] (V : Highest F) (S : Finset V.I)

theorem left_fixed (h : V.IsCut S d) (g : G.Point K)
    {u : G.Point K} (hu : u ∈ BigCell.lower d) :
    (u*g).eval (V.minor S) = g.eval (V.minor S) := by
  unfold BigCell.lower at hu
  induction hu using Submonoid.closure_induction generalizing g with
  | mem x hx =>
    obtain ⟨a,ha,q,z,rfl⟩ := hx
    exact V.root_left S (h a ha) q g z
  | one => rw [one_mul]
  | mul x y _ _ hx hy => rw [mul_assoc,hx,hy]

theorem right_fixed (h : V.IsCut S d) (g : G.Point K)
    {v : G.Point K} (hv : v ∈ upper d) :
    (g*v).eval (V.minor S) = g.eval (V.minor S) := by
  unfold upper at hv
  induction hv using Submonoid.closure_induction generalizing g with
  | mem x hx =>
    obtain ⟨a,ha,q,z,rfl⟩ := hx
    exact V.root_right S (h a ha) q g z
  | one => rw [mul_one]
  | mul x y _ _ hx hy => rw [← mul_assoc,hy,hx]

theorem principal (h : V.IsCut S d) : BigCell.Principal d (V.mass S) (V.minor S) := by
  intro u hu t v hv
  rw [V.right_fixed S h _ hv,V.left_fixed S h _ hu,V.minor_torus]

theorem realize (h : V.IsCut S d) : BigCell.Realizes d (V.mass S) :=
  ⟨_,V.principal S h⟩

end Highest

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
