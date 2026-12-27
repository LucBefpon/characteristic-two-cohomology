import PhaseTwo.DerivedCoverUniversal
import PhaseTwo.ManuscriptSquaresMotion

/-!
# The full centralizer of a subgroup as a closed subgroup scheme

The commutation test includes all subsequent extensions of a given test
algebra. Coefficients of the difference between conjugation and the trivial
action supply the ideal of the equalizer.
-/
namespace PhaseTwo.ManuscriptCentral
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Cartier
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 160000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}

open Algebra.TensorProduct
variable (π : H.Hom G)

def points (R : Type) [CommRing R] [Algebra K R] : Subgroup (G.Point R) where
  carrier := {x | ∀ (S : Type) [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (y : H.Point S),
    π.point y * Point.extend f x = Point.extend f x * π.point y}
  one_mem' := fun S _ _ f y => by rw [map_one,mul_one,one_mul]
  mul_mem' := by
    intro x z hx hz S _ _ f y
    rw [map_mul,← mul_assoc,hx S f y,mul_assoc,hz S f y,mul_assoc]
  inv_mem' := by
    intro x hx S _ _ f y
    rw [map_inv]
    exact (Commute.inv_right (show Commute _ _ from hx S f y)).eq

def hpoint (R : Type) [CommRing R] [Algebra K R] :
    G.Point (B ⊗[K] R) := π.point (⟨includeLeft⟩ : H.Point (B ⊗[K] R))

def motion (x : G.Point R) : G.Point (B ⊗[K] R) :=
  (hpoint π R)⁻¹ * Point.extend includeRight x * hpoint π R

theorem commutes (x : G.Point R) :
    x ∈ points π R ↔ motion π x = Point.extend includeRight x := by
  unfold motion
  rw [mul_assoc,inv_mul_eq_iff_eq_mul,eq_comm]
  constructor
  · intro h
    exact h (B ⊗[K] R) includeRight ⟨includeLeft⟩
  intro h S _ _ f y
  let e := productMap y.eval f
  have hl : Point.extend e (hpoint π R) = π.point y :=
    Point.ext (AlgHom.ext fun a => product_left _ _ (π.pull a))
  have hr : Point.extend e (Point.extend includeRight x : G.Point (B ⊗[K] R)) =
      Point.extend f x := Point.ext (AlgHom.ext fun a => product_right _ _ (x.eval a))
  have he := congrArg (Point.extend e) h
  rwa [map_mul,map_mul,hl,hr] at he

def diff (a : A) : B ⊗[K] A :=
  (motion π G.generic).eval a - (1:B) ⊗ₜ[K] a

def ideal : Ideal A := Ideal.span
  {a | ∃ (u : B →ₗ[K] K) (b : A), a = slice u (diff π b)}

theorem slice_eval (x : G.Point R) (u : B →ₗ[K] K) (a : A) :
    x.eval (slice u (diff π a)) =
      slice u ((motion π x).eval a - (1:B) ⊗ₜ[K] x.eval a) := by
  let e := Algebra.TensorProduct.map (AlgHom.id K B) x.eval
  have hl : Point.extend e (hpoint π A) = hpoint π R := by
    apply Point.ext
    apply AlgHom.ext
    intro b
    change Algebra.TensorProduct.map _ _ (π.pull b ⊗ₜ[K] (1:A)) = _
    rw [Algebra.TensorProduct.map_tmul,map_one]
    rfl
  have hr : Point.extend e (Point.extend includeRight G.generic : G.Point (B ⊗[K] A)) =
      Point.extend includeRight x := by
    apply Point.ext
    apply AlgHom.ext
    intro b
    change Algebra.TensorProduct.map _ _ ((1:B) ⊗ₜ[K] b) = _
    rw [Algebra.TensorProduct.map_tmul,map_one]
    rfl
  have hs (t : B ⊗[K] A) : x.eval (slice u t) = slice u (e t) := by
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
    | tmul a b =>
      rw [slice_tmul,map_smul]
      dsimp only [e]
      rw [Algebra.TensorProduct.map_tmul,slice_tmul]
      rfl
  have he : Point.extend e (motion π G.generic) = motion π x := by
    rw [motion,motion,map_mul,map_mul,map_inv,hl,hr]
  rw [hs,diff,map_sub]
  have hm : e ((motion π G.generic).eval a) = (motion π x).eval a :=
    congrArg (fun w : G.Point (B ⊗[K] R) => w.eval a) he
  rw [hm]
  dsimp only [e]
  rw [Algebra.TensorProduct.map_tmul,map_one]

theorem test (x : G.Point R) :
    x ∈ points π R ↔ ideal π ≤ RingHom.ker x.eval.toRingHom := by
  rw [commutes,ideal,Ideal.span_le]
  constructor
  · rintro h _ ⟨u,b,rfl⟩
    change x.eval _ = 0
    rw [slice_eval,h]
    exact (congrArg (slice u) (sub_self ((1:B) ⊗ₜ[K] x.eval b))).trans (map_zero _)
  intro h
  apply Point.ext
  apply AlgHom.ext
  intro b
  apply slice_ext
  intro u
  have he : x.eval (slice u (diff π b)) = 0 := h ⟨u,b,rfl⟩
  rw [slice_eval,map_sub,sub_eq_zero] at he
  exact he

def equations : G.SubgroupEquations where
  ideal := ideal π
  points := points π
  test _ _ _ := test π

end
end PhaseTwo.ManuscriptCentral
