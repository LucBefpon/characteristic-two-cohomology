import Char2AtlasDiagonal

/-!
A local homomorphism out of a point ring extending a fixed generic map
has at most one center on a separated atlas. This also handles maps from
local rings of products whose residue fields need not be the ground field.
-/
namespace Char2Atlas
open PrimeSpectrum Algebra.TensorProduct
open CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K E Y ι S H : Type} [Field K] [Field E] [Algebra K E]
  [TopologicalSpace Y] {L : Y → Subalgebra K E} {T B : Subalgebra K E}
  [CommRing S] [Algebra K S] [CommRing H] {j : S →+* H} {φ : E →+* H}

/-- The usual center of a map of the generic fields on a local test ring.
The homomorphism on stalks is local and commutes with the generic maps. -/
def Center (L : Y → Subalgebra K E) (j : S →+* H) (φ : E →+* H) (y : Y) : Prop :=
  ∃ u : L y →ₐ[K] S, IsLocalHom u ∧ ∀ a, j (u a) = φ a

omit [TopologicalSpace Y] in
theorem Center.self (L : Y → Subalgebra K E) (y : Y) :
    Center L (L y).val.toRingHom (RingHom.id E) y :=
  ⟨AlgHom.id K (L y), ⟨fun _ h => h⟩, fun _ => rfl⟩

omit [TopologicalSpace Y] in
theorem Center.comp {y z : Y} {ψ : E →+* E} (hy : Center L j φ y)
    (hz : Center L (L y).val.toRingHom ψ z) : Center L j (φ.comp ψ) z := by
  obtain ⟨u, hu, eu⟩ := hy
  obtain ⟨v, hv, ev⟩ := hz
  refine ⟨u.comp v, ⟨fun a h => hv.map_nonunit a (hu.map_nonunit _ h)⟩, fun a => ?_⟩
  exact (eu (v a)).trans (congrArg φ (ev a))

theorem product_compare {u : T →ₐ[K] S} {v : B →ₐ[K] S}
    (hu : ∀ a, j (u a) = φ a) (hv : ∀ b, j (v b) = φ b) (w : T ⊗[K] B) :
    j (productMap u v w) = φ (productMap T.val B.val w) := by
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul a b => rw [productMap_apply_tmul, productMap_apply_tmul, map_mul, map_mul, hu, hv]; rfl

variable [∀ y, IsLocalRing (L y)] [PreirreducibleSpace Y] [IsLocalRing S]

namespace Affine
variable (c : Affine L T) (d : Affine L B)

omit [PreirreducibleSpace Y] in
theorem diagonal_left [IsFractionRing T E] (p : PrimeSpectrum T)
    (ht : T ≤ L (c.pt p)) (hb : B ≤ L (c.pt p)) (a : T) :
    includeLeft (S := K) a ∈ (diagonalPoint ht hb).asIdeal ↔ a ∈ p.asIdeal := by
  change productMap (Subalgebra.inclusion ht) (Subalgebra.inclusion hb)
    (includeLeft (S := K) a) ∈ IsLocalRing.maximalIdeal (L (c.pt p)) ↔ _
  rw [product_left]
  exact ((c.marked p).base a).choose_spec

theorem diagonal_lift [IsFractionRing T E]
    (sep : IsClosed (c.diagonal d)) (hj : Function.Injective j)
    {u : T →ₐ[K] S} {v : B →ₐ[K] S}
    (hu : ∀ a, j (u a) = φ a) (hv : ∀ b, j (v b) = φ b) :
    (⟨(IsLocalRing.maximalIdeal S).comap (productMap u v), inferInstance⟩ :
      PrimeSpectrum (T ⊗[K] B)) ∈ c.diagonal d := by
  let w : PrimeSpectrum (T ⊗[K] B) :=
    ⟨(IsLocalRing.maximalIdeal S).comap (productMap u v), inferInstance⟩
  have hg := c.generic_in (V := d.domain) ⟨_, d.mem_domain ⊥⟩
  let η := diagonalPoint (c.le_at (c.mem_domain ⊥)) (d.le_at hg)
  have hη : η ∈ c.diagonal d := ⟨_, c.mem_domain ⊥, hg, rfl⟩
  refine (closure_minimal (Set.singleton_subset_iff.mpr hη) sep)
    ((le_iff_mem_closure η w).mp ?_)
  intro a ha
  have hz : productMap T.val B.val a = 0 := by
    rw [← product_val (c.le_at (c.mem_domain ⊥)) (d.le_at hg)]
    exact c.zero_at_generic _ ha
  have he : productMap u v a = 0 := hj (by rw [product_compare hu hv, hz, map_zero, map_zero])
  change productMap u v a ∈ IsLocalRing.maximalIdeal S
  rw [he]
  exact (IsLocalRing.maximalIdeal S).zero_mem

omit [PreirreducibleSpace Y] in
theorem local_comap [IsFractionRing T E] (p : PrimeSpectrum T)
    (u : L (c.pt p) →ₐ[K] S) (hu : IsLocalHom u) (a : T) :
    u (Subalgebra.inclusion (c.le_at (c.mem_domain p)) a) ∈ IsLocalRing.maximalIdeal S ↔
      a ∈ p.asIdeal := by
  rw [← ((c.marked p).base a).choose_spec]
  exact not_congr (isUnit_map_iff u _)

theorem unique_center [IsFractionRing T E] [IsFractionRing B E]
    (sep : IsClosed (c.diagonal d)) (hj : Function.Injective j)
    {p : PrimeSpectrum T} {q : PrimeSpectrum B}
    (hp : Center L j φ (c.pt p)) (hq : Center L j φ (d.pt q)) : c.pt p = d.pt q := by
  obtain ⟨u, hu, eu⟩ := hp
  obtain ⟨v, hv, ev⟩ := hq
  let i := Subalgebra.inclusion (c.le_at (c.mem_domain p))
  let k := Subalgebra.inclusion (d.le_at (d.mem_domain q))
  let f := u.comp i
  let g := v.comp k
  let w : PrimeSpectrum (T ⊗[K] B) :=
    ⟨(IsLocalRing.maximalIdeal S).comap (productMap f g), inferInstance⟩
  have hw : w ∈ c.diagonal d := c.diagonal_lift d sep hj
    (u := f) (v := g) (φ := φ) (fun a => eu (i a)) (fun b => ev (k b))
  obtain ⟨x, ht, hb, he⟩ := hw
  have ep : c.pt p = x := by
    obtain ⟨r, rfl⟩ := ht
    have hpr : p = r := by
      apply PrimeSpectrum.ext
      ext a
      rw [← c.diagonal_left r (c.le_at (c.mem_domain r)) (d.le_at hb) a, ← he]
      change _ ↔ productMap f g (includeLeft (S := K) a) ∈ IsLocalRing.maximalIdeal S
      rw [product_left]
      exact (c.local_comap p u hu a).symm
    rw [hpr]
  obtain ⟨s, rfl⟩ := hb
  have hqs : q = s := by
    apply PrimeSpectrum.ext
    ext b
    rw [← d.diagonal_right s (c.le_at ht) (d.le_at (d.mem_domain s)) b, ← he]
    change _ ↔ productMap f g (includeRight b) ∈ IsLocalRing.maximalIdeal S
    rw [product_right]
    exact (d.local_comap q v hv b).symm
  rw [ep, hqs]

end Affine

theorem ClosedDiagonal.unique_center {T : ι → Subalgebra K E}
    [∀ i, IsFractionRing (T i) E] {c : ∀ i, Affine L (T i)}
    (sep : ClosedDiagonal c) (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    (hj : Function.Injective j) {y z : Y} (hy : Center L j φ y) (hz : Center L j φ z) :
    y = z := by
  obtain ⟨i, p, rfl⟩ := cover y
  obtain ⟨k, q, rfl⟩ := cover z
  exact (c i).unique_center (c k) (sep i k) hj hy hz

end
end Char2Atlas
