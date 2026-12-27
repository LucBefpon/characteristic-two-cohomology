import PhaseTwo.RegularLiftProjection

/-!
# The multiplication defect of a regular lift

The relative error takes values in the central kernel. Over a
square-zero ideal its coordinate differences are additive regular
two-cocycles for the trivial action.
-/
namespace PhaseTwo.RegularLift
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {E A Ω : Type} [Field E] [CommRing A] [Algebra E A]
    {R S : Type} [CommRing R] [CommRing S]
    {v : Ω → A →ₐ[E] E} {i : E →+* R} {j : E →+* S}

variable {L B C : Type} [Field L] [CommRing B] [Algebra L B] [CommRing C] [Algebra L C]
    [Algebra L R] [Algebra L S] {Y : AffineGroup L B} {G : AffineGroup L C}
    {X : AffineGroup E A}

def points (X : AffineGroup E A) (x : X.Point E) := x.eval

def pairs (X : AffineGroup E A) (s : X.Point E × X.Point E) :
    A ⊗[E] A →ₐ[E] E := productMap s.1.eval s.2.eval

def defect {P Q : Type} [Group P] [Group Q] (f : P → Q) (s : P × P) : Q :=
  f s.1 * f s.2 * (f (s.1 * s.2))⁻¹

theorem defect_trivial {P Q U : Type} [Group P] [Group Q] [Group U] {f : P → Q}
    (π : Q →* U) {g : P →* U} (h : ∀ s, π (f s) = g s) (s : P × P) :
    π (defect f s) = 1 := by
  rw [defect,map_mul,map_mul,map_inv,h,h,h,map_mul,mul_inv_cancel]

theorem defect_law {P Q : Type} [Group P] [Group Q] {f : P → Q}
    (hc : ∀ s, defect f s ∈ Subgroup.center Q) (x y z : P) :
    defect f (x,y) * defect f (x*y,z) =
      defect f (x,y*z) * defect f (y,z) := by
  have h := Subgroup.mem_center_iff.mp (hc (y,z))
  have h₁ := h (defect f (x,y*z))
  rw [h₁]
  have h₂ := h (f x)
  calc
    _ = f x * defect f (y,z) * f (y*z) * (f (x*(y*z)))⁻¹ := by
      simp only [defect,mul_assoc]
      group
    _ = _ := by rw [h₂]; unfold defect; group

variable {f : X.Point E → Y.Point R}

theorem Family.defect_regular (h : Family (points X) i f) :
    Family (pairs X) i (defect f) := by
  have h₁ : Family (pairs X) i (fun s => f s.1) := h.precomp (w := pairs X) Prod.fst fun a =>
    ⟨a ⊗ₜ[E] 1,fun s => by rw [pairs,productMap_apply_tmul,map_one,mul_one]; rfl⟩
  have h₂ : Family (pairs X) i (fun s => f s.2) := h.precomp (w := pairs X) Prod.snd fun a =>
    ⟨1 ⊗ₜ[E] a,fun s => by rw [pairs,productMap_apply_tmul,map_one,one_mul]; rfl⟩
  have h₃ : Family (pairs X) i (fun s => f (s.1*s.2)) :=
    h.precomp (w := pairs X) (fun s => s.1*s.2) fun a => ⟨X.Δ a, fun s => Point.mul_eval s.1 s.2 a⟩
  change Family (pairs X) i (((fun s : X.Point E × X.Point E => f s.1) *
    (fun s => f s.2)) * (fun s => f (s.1*s.2))⁻¹)
  exact (h₁.mul h₂).mul h₃.inv

def Cocycle {P : Type} [Group P] (c : P × P → R) : Prop :=
  ∀ x y z : P, c (x,y) + c (x*y,z) = c (x,y*z) + c (y,z)

theorem defect_cocycle {p : R →ₐ[L] S} (hq : RingHom.ker p ^ 2 = ⊥)
    (h : ∀ s, Point.extend p (defect f s) = 1)
    (hc : ∀ s, defect f s ∈ Subgroup.center (Y.Point R)) (b : B) :
    Cocycle (differences (defect f) b) := by
  intro x y z
  unfold differences
  rw [← deviation_mul hq (h _) (h _),← deviation_mul hq (h _) (h _),defect_law hc]

end
end PhaseTwo.RegularLift
