import PhaseTwo.ManuscriptCentralRepresent
import PhaseTwo.ABFamilyTensor

/-!
# Products in the augmentation ideal contribute only lower-order equations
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

theorem generator (u : B →ₗ[K] K) (a : A) : slice u (diff π a) ∈ ideal π :=
  Ideal.subset_span ⟨u,a,rfl⟩

theorem diff_mul (u : B →ₗ[K] K) {a b : A} (ha : a ∈ G.m) (hb : b ∈ G.m) :
    slice u (diff π (a*b)) ∈ G.m * ideal π := by
  let i : A →ₐ[K] B ⊗[K] A := includeRight
  let f := (motion π G.generic).eval
  have hd (v : A) : diff π v ∈ (ideal π).map i :=
    (ABFamily.mem_iff _ _).mpr fun z => generator π z v
  have hle : ideal π ≤ G.m := fun x hx => (G.mem_m _).mpr ((equations π).counit x hx)
  have hf : f a ∈ G.m.map i := by
    have h' : diff π a ∈ G.m.map i := Ideal.map_mono hle (hd a)
    exact (G.m.map i).sub_mem_iff_left (Ideal.mem_map_of_mem i ha) |>.mp h'
  refine (ABFamily.mem_iff (G.m * ideal π) _).mp ?_ u
  rw [Ideal.map_mul]
  have he : diff π (a*b) = f a * diff π b + i b * diff π a := by
    change f (a*b) - i (a*b) = f a * (f b - i b) + i b * (f a - i a)
    rw [map_mul,map_mul]
    ring
  rw [he]
  exact Submodule.add_mem _ (Ideal.mul_mem_mul hf (hd b))
    (Ideal.mul_mem_mul (Ideal.mem_map_of_mem i hb) (hd a))

theorem diff_sq (u : B →ₗ[K] K) {b : A} (hb : b ∈ G.m^2) :
    slice u (diff π b) ∈ G.m * ideal π := by
  rw [pow_two] at hb
  refine Submodule.mul_induction_on hb (fun _ ha _ hc => diff_mul π u ha hc) ?_
  intro x y hx hy
  have he : diff π (x+y) = diff π x + diff π y := by
    rw [diff,diff,diff,map_add,TensorProduct.tmul_add,add_sub_add_comm]
  rw [he,map_add]
  exact Submodule.add_mem _ hx hy

theorem diff_centered (a : A) : diff π (G.centered a) = diff π a := by
  let i : A →ₐ[K] B ⊗[K] A := includeRight
  let f := (motion π G.generic).eval
  change f (G.centered a) - i (G.centered a) = f a - i a
  rw [centered_apply,map_sub,map_sub,AlgHom.commutes,AlgHom.commutes,sub_sub_sub_cancel_right]

theorem diff_sub (a b : A) : diff π (a-b) = diff π a - diff π b := by
  rw [diff,diff,diff,map_sub,TensorProduct.tmul_sub,sub_sub_sub_comm]

end
end PhaseTwo.ManuscriptCentral
