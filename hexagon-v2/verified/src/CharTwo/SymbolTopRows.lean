import CharTwo.SymbolStageExact
import CharTwo.SymbolBlocks

/-!
# Coordinates of a top class

The self-dual rows jointly detect the class modulo lower-stage elements
and norms. Their equivariance requires no action on the exchanged
summands. It is enough that each self-dual coordinate transforms by the
diagonal tensor-square action.
-/
namespace CharTwo.Symbol.Stage.Projection
open Frontier.Tate Flip
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K V E I : Type} [Field K] [AddCommGroup V] [Module K V]
  {s : V →ₗ[K] V} {P Q : Stage s}
  {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
  [AddCommGroup E] [Module K E] (q : Projection P Q (swap K M E))

def components : fixed Q.act →ₗ[K] ∀ i, H (flip K (M i)) := (classes K M E).comp q.rowMap

theorem components_apply (x : fixed Q.act) (i : I) (y : fixed (flip K (M i)))
    (he : (q.p x.val).1 i = y.val) : q.components x i = cls _ y :=
  classes_apply K M E (q.fixedMap x) i y he

theorem components_zero (x : fixed Q.act) : q.components x = 0 ↔ x.val.val ∈ P.lower Q := by
  rw [← q.zero_iff_lower]
  change classes K M E (q.rowMap x) = 0 ↔ _
  rw [← map_zero (classes K M E), (classes_bijective K M E).1.eq_iff]

theorem components_eq (x y : fixed Q.act) :
    q.components x = q.components y ↔ x.val.val - y.val.val ∈ P.lower Q := by
  rw [← sub_eq_zero, ← map_sub, q.components_zero]
  rfl

theorem components_norm {x y : fixed Q.act} (h : x.val.val - y.val.val ∈ Q.norms) :
    q.components x = q.components y :=
  (q.components_eq x y).mpr ((show Q.norms ≤ P.lower Q from le_sup_right) h)

theorem components_move (x y : fixed Q.act) (i : I) (f : M i →ₗ[K] M i)
    (h : TensorProduct.map f f ((q.p x.val).1 i) = (q.p y.val).1 i) :
    move f (q.components x i) = q.components y i := by
  let c (z : fixed Q.act) : fixed (flip K (M i)) := ⟨(q.p z.val).1 i,
    congrArg (fun a : Blocks K M E => a.1 i) (fixed_eq (q.fixedMap z))⟩
  rw [q.components_apply x i (c x) rfl, q.components_apply y i (c y) rfl]
  exact push_induces _ (flip_map f) _ _ h

theorem components_tensor (x : fixed Q.act) (i : I) (v : M i)
    (h : (q.p x.val).1 i = v ⊗ₜ[K] v) : q.components x i = tensorClass K v :=
  q.components_apply x i _ h

theorem components_off (x : fixed Q.act) (i : I) (h : (q.p x.val).1 i = 0) :
    q.components x i = 0 := (q.components_apply x i 0 h).trans (map_zero _)

theorem components_some {x : fixed Q.act} (h : x.val.val ∉ P.lower Q) :
    ∃ i, q.components x i ≠ 0 := by
  by_contra! hn
  exact h ((q.components_zero x).mp (funext hn))

end
end CharTwo.Symbol.Stage.Projection
