import PhaseTwo.ParityLeviTensor

/-!
# Restriction to the Levi and homogeneous relations

Restriction is an equality of tensors, so it remains valid on the test
point over the whole threefold. Homogeneous equations on the extended
coordinates are detected on the dense opposite product.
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

def pull (ι : M.Hom G) (F : Type) [Field F] [Algebra K F] :
    F ⊗[K] A →ₐ[K] F ⊗[K] B :=
  Algebra.TensorProduct.map (AlgHom.id K F) ι.pull

theorem pull_specialize (ι : M.Hom G) (m : M.Point K) (z : F ⊗[K] A) :
    AffineGroup.specialize F m (pull ι F z) = AffineGroup.specialize F (ι.point m) z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | tmul t a => rw [pull,map_tmul,AlgHom.id_apply,specialize_simple,specialize_simple,Hom.point_eval]

theorem pull_values (ι : M.Hom G) {R : Type} [CommRing R] [Algebra K R] [Algebra F R]
    [IsScalarTower K F R] (m : M.Point R) (z : F ⊗[K] A) :
    values F m (pull ι F z) = values F (ι.point m) z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | tmul t a => rw [pull,map_tmul,AlgHom.id_apply,values_tmul,values_tmul,Hom.point_eval]

theorem quad_scale {a b : F} (c : F) (u v : Fin 4 → F) :
    quad a b (fun i => c * u i) (fun i => c * v i) = c^2 * quad a b u v := by
  unfold quad
  ring

theorem specialize_quad (g : G.Point K) (a b : F) (u v : Fin 4 → F ⊗[K] A) :
    AffineGroup.specialize F g (quad a b u v) =
      quad a b (AffineGroup.specialize F g ∘ u) (AffineGroup.specialize F g ∘ v) :=
  quad_map (values F (AffineGroup.base F g)) a b u v

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K B]

theorem Extends.restrict {b : F ⊗[K] B} {z d : F ⊗[K] A} (h : Extends ι T η b z d)
    (redM : M.Reductive) : pull ι F z = b := by
  apply (M.separating_of_smooth redM.smooth).specialize_ext
  intro m
  have he := h.2 1 (T.rising _).one_mem m 1 (T.rising _).one_mem
  rw [mul_one,one_mul,h.1,one_mul] at he
  exact (pull_specialize ι m z).trans he

theorem Extends.at_point {b : F ⊗[K] B} {z d : F ⊗[K] A} (h : Extends ι T η b z d)
    (redM : M.Reductive) {R : Type} [CommRing R] [Algebra K R] [Algebra F R]
    [IsScalarTower K F R] (m : M.Point R) :
    values F (ι.point m) z = values F m b := by
  rw [← pull_values,h.restrict redM]

variable [Algebra.FiniteType K A]

theorem extend_quad (redM : M.Reductive) (redG : G.Reductive)
    (hc : ι.ClosedImmersion) (hT : (ι.point (R := K)).range = T.central ⊤)
    (hr : T.RegularLine η) {a b : F}
    {u v : Fin 4 → F ⊗[K] B} {s t : Fin 4 → F ⊗[K] A} {d : F ⊗[K] A}
    (hs : ∀ i, Extends ι T η (u i) (s i) d) (ht : ∀ i, Extends ι T η (v i) (t i) d)
    (h : quad a b u v = 0) : quad a b s t = 0 := by
  apply dense_tensor redM redG hc hT hr
  intro l hl m w hw
  let g := l*ι.point m*w
  let c := AffineGroup.specialize F g d
  have hu : AffineGroup.specialize F g ∘ s = fun i => c * (AffineGroup.specialize F m ∘ u) i :=
    funext fun i => (hs i).2 _ hl m _ hw
  have hv : AffineGroup.specialize F g ∘ t = fun i => c * (AffineGroup.specialize F m ∘ v) i :=
    funext fun i => (ht i).2 _ hl m _ hw
  rw [specialize_quad,hu,hv,quad_scale,← specialize_quad,h,map_zero,mul_zero]

end
end PhaseTwo.Parity.Levi
