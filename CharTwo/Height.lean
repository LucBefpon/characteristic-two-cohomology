import CharTwo.WeightSplitting

/-!
# The actual increasing height filtration

The definition takes the largest submodule all of whose weights have
bounded height, without a choice of a good filtration. Exhaustion follows
from finite expansion of each orbit in a rational representation.
-/
namespace CharTwo.AffineGroup
open CharTwo.Lattice
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A B M : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A}

namespace Representation

theorem stable_of_points (hd : G.separating) (V : G.Representation M) (S : Submodule K M)
    (hs : Symbol.Weights.Stable (onPoints V) S) {x : M} (hx : x ∈ S) (u : G.Dual) :
    V.action u x ∈ S := by
  have he : TensorProduct.map S.mkQ LinearMap.id (V.coact x) = (0 : (M ⧸ S) ⊗[K] A) := by
    apply hd.tensor
    intro g
    rw [Bar.FiniteGroup.slice_map, map_zero]
    exact (Submodule.Quotient.mk_eq_zero S).mpr (hs g x hx)
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change S.mkQ (Bar.FiniteGroup.slice u.lin (V.coact x)) = 0
  rw [← Bar.FiniteGroup.slice_map, he, map_zero]

end Representation

namespace Flag.Data
variable [Infinite K] {F : G.Flag} (d : F.Data) (V : G.Representation M)

abbrev weight (a : F.P) := d.weights.eig (Representation.onPoints V) a
abbrev W (m : ℤ) := (d.split V).level m

theorem W_weight {m : ℤ} {a : F.P} {x : M} (hx : x ∈ d.W V m) (ha : x ∈ d.weight V a)
    (hn : x ≠ 0) : d.height a ≤ m := (d.split V).height_le ((d.split V).bound hx) ha hn

theorem W_maximal {m : ℤ} {S : Submodule K M}
    (hs : Symbol.Weights.Stable (Representation.onPoints V) S)
    (hb : ∀ i, ∀ x ∈ S, x ∈ d.weight V i → x ≠ 0 → d.height i ≤ m) : S ≤ d.W V m := by
  apply (d.split V).level_maximal hs
  intro x hx i hi
  by_contra hn
  exact hi.not_ge (hb i _ ((d.split V).proj_mem (fun t _ => hs t) hx i)
    ((d.split V).weight_proj i x) hn)

theorem W_rational (hd : G.separating) {m : ℤ} {x : M} (hx : x ∈ d.W V m) (u : G.Dual) :
    V.action u x ∈ d.W V m :=
  Representation.stable_of_points hd V _ ((d.split V).level_stable m) hx u

theorem W_mono : Monotone (d.W V) := (d.split V).level_mono

theorem W_exhaustive (x : M) : ∃ m : ℤ, x ∈ d.W V m := by
  let e := Module.Basis.ofVectorSpace K A
  obtain ⟨S, hs⟩ := Bar.FiniteGroup.slices_finite e (V.coact x)
  let v := fun i => Bar.FiniteGroup.slice (e.coord i) (V.coact x)
  let T := S.biUnion (fun i => (d.split V).support (v i))
  obtain ⟨m, hm⟩ := (T.finite_toSet.image d.height).bddAbove
  refine ⟨m, fun g j hj => ?_⟩
  change (d.split V).proj j (Bar.FiniteGroup.slice g.eval.toLinearMap (V.coact x)) = 0
  rw [← hs S (Finset.Subset.refl S)]
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Bar.FiniteGroup.slice_simple, map_smul]
  have hn : j ∉ (d.split V).support (v i) := fun h =>
    hj.not_ge (hm ⟨j, Finset.mem_biUnion.mpr ⟨i, hi, h⟩, rfl⟩)
  exact (congrArg (_ • ·) ((d.split V).zero_outside hn)).trans (smul_zero _)

variable (X : G.AlgebraAction B)

theorem weight_mul {i j : F.P} {x y : B} (hx : x ∈ d.weight X.rep i)
    (hy : y ∈ d.weight X.rep j) : x*y ∈ d.weight X.rep (i+j) := by
  apply (d.eig_iff X.rep).mpr
  intro t
  rw [X.act_rep, map_mul, ← X.act_rep, ← X.act_rep, (d.eig_iff X.rep).mp hx,
    (d.eig_iff X.rep).mp hy, character_add, Units.val_mul, smul_mul_assoc, mul_smul_comm, mul_smul]

theorem bound_mul {m n : ℤ} {x y : B}
    (hx : (d.split X.rep).Bound m x) (hy : (d.split X.rep).Bound n y) :
    (d.split X.rep).Bound (m+n) (x*y) := by
  let s := d.split X.rep
  intro i hi
  rw [← s.sum_proj x, ← s.sum_proj y, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hj : m < d.height j
  · rw [hx j hj, zero_mul, map_zero]
  by_cases hk : n < d.height k
  · rw [hy k hk, mul_zero, map_zero]
  exact s.proj_other (by
    intro he
    change m+n < d.height i at hi
    rw [he, height_add] at hi
    omega) (d.weight_mul X (s.weight_proj j x) (s.weight_proj k y))

theorem W_mul {m n : ℤ} {x y : B} (hx : x ∈ d.W X.rep m) (hy : y ∈ d.W X.rep n) :
    x*y ∈ d.W X.rep (m+n) := by
  intro g
  rw [X.act_rep, map_mul, ← X.act_rep, ← X.act_rep]
  exact d.bound_mul X (hx g) (hy g)

theorem W_one : (1 : B) ∈ d.W X.rep 0 := by
  have hw : (1 : B) ∈ d.weight X.rep 0 := by
    apply (d.eig_iff X.rep).mpr
    intro t
    rw [X.act_rep, map_one, character_zero, Units.val_one, one_smul]
  intro g
  rw [X.act_rep, map_one]
  exact (d.split X.rep).bound_single hw (le_of_eq d.height_zero)

theorem W_act {m : ℤ} {x : B} (hx : x ∈ d.W X.rep m) (g : G.Point K) :
    X.act g x ∈ d.W X.rep m := by
  rw [← X.act_rep]
  exact (d.split X.rep).level_stable m g x hx

end Flag.Data
end
end CharTwo.AffineGroup
