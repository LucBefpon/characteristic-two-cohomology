import PhaseTwo.HeightRational
import PhaseTwo.HeightOrbitBound
import CharTwo.CartanAlgebra
import CharTwo.SchemeHeight

/-!
# Effective descent of the geometric height filtration

This construction applies to an arbitrary algebra action with a
specified compatible geometric extension. There is no assumption on
the presence of a torus or a Borel over the initial field.
-/
namespace PhaseTwo.HeightField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
  {e : R →+* S} (h : Scalar.Extends K L e)
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {X : G.AlgebraAction R} {Y : (G.extendField L).AlgebraAction S}
  (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))

variable [CharP L 2] [IsAlgClosed L] {F : (G.extendField L).Flag} (d : F.Data)

def stages (Y : (G.extendField L).AlgebraAction S) : Increasing K R where
  space m := ground h (d.W Y.rep m)
  one := by
    rw [mem_ground,map_one]
    exact d.W_one Y
  mul := by
    intro m n x y hx hy
    rw [mem_ground,map_mul]
    exact d.W_mul Y hx hy
  mono := fun _ _ hmn _ hx => d.W_mono Y.rep hmn hx
  exhaustive x := d.W_exhaustive Y.rep (e x)

omit [CharP L 2] in
theorem mem_stages (m : ℤ) (x : R) :
    x ∈ (stages h d Y).space m ↔ e x ∈ d.W Y.rep m := Iff.rfl

variable [Algebra.FiniteType K A]

include he

theorem stages_stable (red : G.Reductive) (m : ℤ) :
    ∀ v, ∀ x ∈ (stages h d Y).space m, X.rep.action v x ∈ (stages h d Y).space m :=
  ground_stable h he (W := d.W Y.rep m)
    (fun v _ hx => d.W_rational Y.rep ((G.extendField L).separating_of_smooth
      (red.extendField L).smooth) hx v)

variable [Normal K L]

theorem stages_scalar (red : G.Reductive) (m : ℤ) :
    extendSpace h ((stages h d Y).space m) = d.W Y.rep m := by
  apply extends_space
  intro x hx b
  refine descend h ?_ b
  intro T _ _ _ _ _ _ g c
  exact local_coefficients h he d g red hx c

theorem stages_unique (red : G.Reductive) (m : ℤ) :
    ∃! P : Submodule K R, extendSpace h P = d.W Y.rep m := by
  refine ⟨(stages h d Y).space m,stages_scalar h he d red m,?_⟩
  intro P hP
  exact (ground_extend h P).symm.trans (congrArg (ground h) hP)

theorem stages_greatest (red : G.Reductive) (m : ℤ) :
    IsGreatest {P : Submodule K R | extendSpace h P ∈ d.belowHeight Y.rep m}
      ((stages h d Y).space m) := by
  have hd := d.W_greatest_scheme Y.rep
    ((G.extendField L).separating_of_smooth (red.extendField L).smooth) m
  refine ⟨?_,fun P hp x hx => hd.2 hp ((mem_ground_extend h P x).mpr hx)⟩
  change extendSpace h ((stages h d Y).space m) ∈ d.belowHeight Y.rep m
  rw [stages_scalar h he d red]
  exact hd.1

end
end PhaseTwo.HeightField
