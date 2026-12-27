import PhaseTwo.YonedaScalarSequence
import PhaseTwo.YonedaScalarScale

/-! # Comparison diagrams restrict along any compatible projection of resolutions -/

namespace PhaseTwo.YonedaScalar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Bar CharTwo.Bar.Resolution CharTwo.Bar.Yoneda
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 290000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : Type} [Ring A] [Ring B] [Algebra K A] [Algebra L B]
    {F : A →+* B} {X Y : Obj A} {X' Y' : Obj B} {n : ℕ}
variable [Module.Finite K A] [Module.Finite L B] {ε : A →ₐ[K] K} {θ : B →ₐ[L] L}

structure Projection (ε : A →ₐ[K] K) (θ : B →ₐ[L] L) (F : A →+* B) where
  proj : I θ → I ε
  add (x y : I θ) : proj (x+y) = proj x + proj y
  act (a : A) (x : I θ) : proj (F a • x) = a • proj x
  term {n : ℕ} {x : I θ} : x ∈ Resolution.term θ n → proj x ∈ Resolution.term ε n
  diff (x : I θ) : proj (δ θ x) = δ ε (proj x)

variable (p : Projection ε θ F)

def restrict (i : X.V →ₛₗ[F] X'.V) (v : ToI θ X') : ToI ε X where
  toFun x := p.proj (v (i x))
  map_add' x y := by rw [map_add,map_add,p.add]
  map_smul' a x := by
    change p.proj (v (i (a • x))) = a • p.proj (v (i x))
    rw [map_smulₛₗ,map_smul,p.act]

variable {i : X.V →ₛₗ[F] X'.V} {j : Y.V →ₛₗ[F] Y'.V}
    {a : ToI θ X'} {b : ToI θ Y'} {q : ℕ}

theorem restrict_row {s : Short X Y} {t : Short X' Y'}
    (h : Row K L F s t i j) (r : t.Rep θ q a b) :
    s.Rep ε q (restrict p i a) (restrict p j b) := by
  obtain ⟨k,_,hi,hp⟩ := h
  obtain ⟨f,hf,ha,hb⟩ := r
  refine ⟨restrict p k f,fun m => p.term (hf (k m)),?_,?_⟩
  · intro x
    change p.proj (f (k (s.i x))) = p.proj (a (i x))
    rw [hi,ha]
  · intro m
    change δ ε (p.proj (f (k m))) = p.proj (b (j (s.p m)))
    rw [← p.diff,hb,hp]

theorem restrict_sequence {e : Seq X Y n} {d : Seq X' Y' n}
    (h : Sequence K L F e d i j) (r : d.Rep θ q a b) :
    e.Rep ε q (restrict p i a) (restrict p j b) := by
  induction h generalizing q with
  | one h => cases r with | one t => exact .one (restrict_row p h t)
  | cons h _ _ ih => cases r with | cons f g => exact .cons (restrict_row p h f) (ih g)

end
end PhaseTwo.YonedaScalar
