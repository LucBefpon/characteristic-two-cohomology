import PhaseTwo.DerivedCoverCenter

/-!
# The scheme center over arbitrary fields
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open scoped TensorProduct
open Algebra.TensorProduct
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

namespace SchemeCenter

/-- Commutation is required after every further extension of the test ring. -/
def points (G : AffineGroup K A) (R : Type) [CommRing R] [Algebra K R] :
    Subgroup (G.Point R) where
  carrier := {x | ∀ (S : Type) [CommRing S] [Algebra K S] (f : R →ₐ[K] S),
    Point.extend f x ∈ Subgroup.center (G.Point S)}
  one_mem' := by
    intro S _ _ f
    rw [map_one]
    exact Subgroup.one_mem _
  mul_mem' := by
    intro x y hx hy S _ _ f
    rw [map_mul]
    exact Subgroup.mul_mem _ (hx S f) (hy S f)
  inv_mem' := by
    intro x hx S _ _ f
    rw [map_inv]
    exact Subgroup.inv_mem _ (hx S f)

def left (G : AffineGroup K A) (R : Type) [CommRing R] [Algebra K R] :
    G.Point (A ⊗[K] R) := ⟨includeLeft⟩

def right (x : G.Point R) : G.Point (A ⊗[K] R) := Point.extend includeRight x

theorem commutes (x : G.Point R) :
    x ∈ points G R ↔ left G R * right x = right x * left G R := by
  constructor
  · intro h
    exact Subgroup.mem_center_iff.mp (h (A ⊗[K] R) includeRight) (left G R)
  intro h S _ _ f
  apply Subgroup.mem_center_iff.mpr
  intro y
  let e := productMap y.eval f
  have hl : Point.extend e (left G R) = y := Point.ext (AlgHom.ext fun a => product_left _ _ a)
  have hr : Point.extend e (right x) = Point.extend f x :=
    Point.ext (AlgHom.ext fun a => product_right _ _ (x.eval a))
  have he := congrArg (Point.extend e) h
  rwa [map_mul,map_mul,hl,hr] at he

def ideal (G : AffineGroup K A) : Ideal A := Ideal.span
  {a | ∃ (u : A →ₗ[K] K) (b : A), a =
    slice u ((left G A * right G.generic).eval b) -
    slice u ((right G.generic * left G A).eval b)}

theorem test (x : G.Point R) :
    x ∈ points G R ↔ ideal G ≤ RingHom.ker x.eval.toRingHom := by
  let e := Algebra.TensorProduct.map (AlgHom.id K A) x.eval
  have hl : Point.extend e (left G A) = left G R := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    change Algebra.TensorProduct.map _ _ (a ⊗ₜ[K] (1:A)) = _
    rw [Algebra.TensorProduct.map_tmul,map_one]
    rfl
  have hr : Point.extend e (right G.generic) = right x := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    change Algebra.TensorProduct.map _ _ ((1:A) ⊗ₜ[K] a) = _
    rw [Algebra.TensorProduct.map_tmul,map_one]
    rfl
  have hs (u : A →ₗ[K] K) (y : G.Point (A ⊗[K] A)) (b : A) :
      x.eval (slice u (y.eval b)) = slice u ((Point.extend e y).eval b) := by
    change _ = slice u (Algebra.TensorProduct.map (AlgHom.id K A) x.eval (y.eval b))
    generalize y.eval b = z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
    | tmul a b => rw [slice_tmul,map_smul,Algebra.TensorProduct.map_tmul,slice_tmul]; rfl
  rw [commutes,ideal,Ideal.span_le]
  constructor
  · rintro h _ ⟨u,b,rfl⟩
    apply RingHom.mem_ker.mpr
    change x.eval _ = 0
    rw [map_sub,hs,hs,map_mul,map_mul,hl,hr,h,sub_self]
  intro h
  apply Point.ext
  apply AlgHom.ext
  intro b
  apply slice_ext
  intro u
  have he : x.eval (slice u ((left G A * right G.generic).eval b) -
      slice u ((right G.generic * left G A).eval b)) = 0 := h ⟨u,b,rfl⟩
  rwa [map_sub,hs,hs,map_mul,map_mul,hl,hr,sub_eq_zero] at he

def equations (G : AffineGroup K A) : G.SubgroupEquations where
  ideal := ideal G
  points R _ _ := points G R
  test _ _ _ := test

theorem range (G : AffineGroup K A) (R : Type) [CommRing R] [Algebra K R] :
    ((equations G).incl.point (R := R)).range = points G R :=
  (equations G).range R

theorem geometric_points (sep : G.separating) (R : Type) [CommRing R] [Algebra K R] :
    points G R = Subgroup.center (G.Point R) :=
  Subgroup.ext fun x => (center_iff_geometric sep x).symm

end SchemeCenter
end
end PhaseTwo.DerivedCover

