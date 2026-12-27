import PhaseTwo.ParityLeviFraction
import PhaseTwo.Parity

/-!
# Simultaneous denominators after extending the ground field

The test is defined over an imperfect extension F of the algebraically
closed ground field K. Density is checked on the original K-points by
slicing a tensor against all K-linear functionals on F.
-/
namespace PhaseTwo.Parity.Levi
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.Symbol
open CharTwo.AstraSprint.Levi
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {M : AffineGroup K B}
    {ι : M.Hom G} {r : ℕ} {T : G.Torus r} {η : CharTwo.Lattice r}

open scoped TensorProduct
open Algebra.TensorProduct

variable {F : Type} [Field F] [Algebra K F]

def Extends (ι : M.Hom G) (T : G.Torus r) (η : CharTwo.Lattice r)
    (b : F ⊗[K] B) (z d : F ⊗[K] A) : Prop :=
  (∀ m : M.Point K, AffineGroup.specialize F (ι.point m) d = 1) ∧
    ∀ l ∈ T.rising (-η), ∀ m : M.Point K, ∀ u ∈ T.rising η,
      AffineGroup.specialize F (l*ι.point m*u) z =
        AffineGroup.specialize F (l*ι.point m*u) d * AffineGroup.specialize F m b

theorem specialize_scalar (g : G.Point K) (t : F) (a : A) :
    AffineGroup.specialize F g (t ⊗ₜ[K] a) = algebraMap K F (g.eval a) * t := by
  rw [specialize_simple,Algebra.smul_def]

variable [IsAlgClosed K] [Algebra.FiniteType K B]

theorem extend_tensor (hc : ι.ClosedImmersion) (hT : (ι.point (R := K)).range = T.central ⊤)
    (η : CharTwo.Lattice r) (b : F ⊗[K] B) :
    ∃ z d, Extends ι T η b z d := by
  induction b using TensorProduct.inductionOn with
  | tmul t b =>
    obtain ⟨z,d,hd,hz⟩ := normalized_fraction hc hT η b
    refine ⟨t ⊗ₜ[K] z,1 ⊗ₜ[K] d,fun m => ?_,?_⟩
    · rw [specialize_scalar,Hom.point_eval,hd,map_one,map_one,mul_one]
    intro l hl m u hu
    rw [specialize_scalar,specialize_scalar,specialize_scalar,hz l hl m u hu,map_mul,mul_one,
      mul_assoc]
  | add x y hx hy =>
    obtain ⟨z,d,hd,hz⟩ := hx
    obtain ⟨w,e,he,hw⟩ := hy
    refine ⟨z*e+w*d,d*e,fun m => by rw [map_mul,hd,he,one_mul],?_⟩
    intro l hl m u hu
    rw [map_add,map_mul,map_mul,map_mul,map_add,hz l hl m u hu,hw l hl m u hu]
    ring

theorem extend_family (hc : ι.ClosedImmersion) (hT : (ι.point (R := K)).range = T.central ⊤)
    (η : CharTwo.Lattice r) {I : Type} [Fintype I] (f : I → F ⊗[K] B) :
    ∃ (z : I → F ⊗[K] A) (d : F ⊗[K] A), ∀ i, Extends ι T η (f i) (z i) d := by
  classical
  choose w e he using fun i => extend_tensor hc hT η (f i)
  refine ⟨fun i => w i * ∏ j ∈ Finset.univ.erase i, e j,∏ j, e j,?_⟩
  intro i
  dsimp only
  constructor
  · intro m
    rw [map_prod]
    exact Finset.prod_eq_one fun j _ => (he j).1 m
  intro l hl m u hu
  rw [← Finset.mul_prod_erase _ e (Finset.mem_univ i),map_mul,map_mul,(he i).2 l hl m u hu]
  ring

variable [CharP K 2] [Algebra.FiniteType K A]

theorem dense_tensor (redM : M.Reductive) (redG : G.Reductive)
    (hc : ι.ClosedImmersion) (hT : (ι.point (R := K)).range = T.central ⊤)
    (hr : T.RegularLine η) {z : F ⊗[K] A}
    (h : ∀ l ∈ T.rising (-η), ∀ m : M.Point K, ∀ u ∈ T.rising η,
      AffineGroup.specialize F (l*ι.point m*u) z = 0) : z = 0 := by
  apply slice_ext
  intro f
  rw [map_zero]
  apply dense redM redG hc hT hr
  intro l hl m u hu
  let g := l*ι.point m*u
  change g.eval.toLinearMap (slice f z) = 0
  rw [← slice_exchange,← AffineGroup.specialize_apply g,h l hl m u hu,map_zero]

end
end PhaseTwo.Parity.Levi
