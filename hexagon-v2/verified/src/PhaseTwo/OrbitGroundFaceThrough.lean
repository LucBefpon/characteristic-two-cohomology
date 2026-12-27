import PhaseTwo.OrbitGroundFaceTransfer
import PhaseTwo.GaloisBlockNatural

/-! # The kernel and degree tests pass through ambient and quotient isomorphisms -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo GaloisAction GaloisBlock
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {K E R S I : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {s : System K E R I} {f : R →ₐ[K] S} {P : Set I}
open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction WeightBlock
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S}
    {U : ℤ → Submodule K R} {V : ℤ → Submodule K S}
variable {D : ℕ → Submodule K R} {F : ℕ → Submodule K S}
    (b : Retraction X Y U V D F f)
variable {R' S' : Type} [CommRing R'] [Algebra K R'] [CommRing S'] [Algebra K S']
    {X' : G.AlgebraAction R'} {Y' : G.AlgebraAction S'}
    {U' : ℤ → Submodule K R'} {V' : ℤ → Submodule K S'}
    {D' : ℕ → Submodule K R'} {F' : ℕ → Submodule K S'}
    {f' : R' →ₐ[K] S'} {e : R ≃ₐ[K] R'} {w : S ≃ₐ[K] S'}


theorem extend_membership {M : Submodule K S} {N : Submodule K S'}
    (hz : ∀ y, w y ∈ N ↔ y ∈ M) (z : E ⊗[K] S) :
    extend E w z ∈ N.baseChange E ↔ z ∈ M.baseChange E := by
  have he (u : E →ₗ[K] K) : CharTwo.slice u (extend E w z) = w (CharTwo.slice u z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | tmul c x => rw [extend_tmul,slice_tmul,slice_tmul,map_smul]
  rw [GaloisProjection.submodule_iff,GaloisProjection.submodule_iff]
  exact forall_congr' fun u => by rw [he,hz]

theorem extend_square (h : ∀ x, f' (e x) = w (f x)) (z : E ⊗[K] R) :
    extendMap E f' (extend E e z) = extend E w (extendMap E f z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul c x => rw [extend_tmul,extendMap_tmul,extendMap_tmul,extend_tmul,h]

theorem Supports.through [Add I] {t : System K E R' I} {d : I → ℕ}
    (p : Supports s f P F d) (m : GaloisBlock.Preserves s t e)
    (hd : ∀ q y, w y ∈ F' q ↔ y ∈ F q) (h : ∀ x, f' (e x) = w (f x)) :
    Supports t f' P F' d := by
  have hm (i : I) (x : E ⊗[K] R) : t.pr i (extend E e x) = 0 ↔ s.pr i x = 0 := by
    rw [← m,map_eq_zero_iff _ (extend E e).injective]
  refine ⟨?_,?_,?_,p.add⟩
  · intro z
    obtain ⟨x,rfl⟩ := (extend E e).surjective z
    rw [extend_square h,map_eq_zero_iff _ (extend E w).injective,p.cut x]
    exact forall_congr' fun i => forall_congr' fun _ => (hm i x).symm
  · intro q z
    obtain ⟨x,rfl⟩ := (extend E e).surjective z
    rw [extend_square h,extend_membership (hd q),p.degree q]
    exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun _ => (hm i x).symm
  intro i hi
  have he := (hm i 1).mpr (p.one i hi)
  rwa [map_one] at he

end
end PhaseTwo.OrbitGroundFace
