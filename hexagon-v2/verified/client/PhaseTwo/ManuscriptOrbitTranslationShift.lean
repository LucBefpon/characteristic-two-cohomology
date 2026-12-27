import PhaseTwo.ManuscriptOrbitTranslationPreimage

/-!
# The translation commutator

On the full preimage of the lower scheme centralizer, taking the
commutator with the chosen representative gives a multiplicative,
central point of square one. This applies to every involution.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Translation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}

variable {j : D.Hom Y} {n : Y.Point K}

def conjugated (n : Y.Point K) (g : Y.Point R) := g * base R n * g⁻¹

def shift (j : D.Hom Y) (n : Y.Point K) : Y.Point B :=
  conjugated n (j.point D.generic) * (base B n)⁻¹

def Central (j : D.Hom Y) (n : Y.Point K) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (d : D.Point R),
    Point.extend d.eval (shift j n) ∈ Subgroup.center (Y.Point R)

theorem conjugated_extend (n : Y.Point K) (g : Y.Point R) (p : R →ₐ[K] S) :
    Point.extend p (conjugated n g) = conjugated n (Point.extend p g) := by
  rw [conjugated,map_mul,map_mul,map_inv,extend_base,conjugated]

theorem shift_eval (j : D.Hom Y) (n : Y.Point K) (d : D.Point R) :
    Point.extend d.eval (shift j n) = conjugated n (j.point d) * (base R n)⁻¹ := by
  rw [shift,map_mul,map_inv,extend_base,conjugated_extend,Hom.point_extend]

theorem Central.translate (h : Central j n) (g : Y.Point R) (d : D.Point R) :
    conjugated n (g * j.point d) = Point.extend d.eval (shift j n) * conjugated n g := by
  have hc := Subgroup.mem_center_iff.mp (h R d) g
  rw [conjugated,conjugated,← mul_assoc _ _ g⁻¹,← mul_assoc _ g,← hc,shift_eval,conjugated]
  group

theorem Central.multiplicative (h : Central j n) : MultiplicativePoint D (shift j n) := by
  intro R _ _ u v
  rw [shift_eval,map_mul,h.translate,mul_assoc]
  have hc := Subgroup.mem_center_iff.mp (h R u) (Point.extend v.eval (shift j n))
  rw [← shift_eval j n u,hc]

theorem Central.square (h : Central j n) (hi : n^2 = 1) : shift j n * shift j n = 1 := by
  have hc : Commute (base B n) (shift j n) :=
    Subgroup.mem_center_iff.mp (h B D.generic) (base B n)
  have h₁ : base B n ^ 2 = 1 := by rw [sq,← base_mul,← sq,hi,base_one]
  have h₂ : (shift j n * base B n)^2 = 1 := by
    rw [shift,inv_mul_cancel_right,conjugated,show ∀ g b : Y.Point B, (g*b*g⁻¹)^2 = g*b^2*g⁻¹
      from fun _ _ => by rw [sq,sq]; group,h₁,mul_one,mul_inv_cancel]
  rwa [hc.symm.mul_pow,h₁,mul_one,sq] at h₂

theorem Central.average [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]
    (h : Central j n) (red : Y.Reductive) (hi : n^2 = 1) :
    Nonempty (Average D (shift j n)) :=
  central_average red h.multiplicative (h.square hi) (h B D.generic)

theorem central_fiber [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K C]
    (red : G.Reductive) (hπ : CentralIsogeny π) (x : Null G)
    (he : π.point n = (expPoint red x).val) : Central (fiber red π x).incl n := by
  intro R _ _ d
  apply hπ.central R
  have h := (fiber_test red π x ((fiber red π x).incl.point d)).mp ⟨d,rfl⟩
  rw [shift_eval,conjugated,map_mul,map_mul,map_mul,map_inv,map_inv,point_base,he,h,
    mul_inv_cancel_right,mul_inv_cancel]

end PhaseTwo.ManuscriptOrbit.Translation
