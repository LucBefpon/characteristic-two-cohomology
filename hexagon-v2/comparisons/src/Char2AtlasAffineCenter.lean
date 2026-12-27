import Char2AtlasCenters

/-! A chart-valued regular map gives a local center by localization.
A single affine chart always has closed diagonal. -/
namespace Char2Atlas
open PrimeSpectrum Algebra.TensorProduct
open CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K E Y S H : Type} [Field K] [Field E] [Algebra K E]
    [TopologicalSpace Y] {L : Y → Subalgebra K E} {T : Subalgebra K E}
    [CommRing S] [Algebra K S] [CommRing H] {j : S →+* H} {φ : E →+* H}

namespace Affine
variable (c : Affine L T) [IsFractionRing T E] [∀ y, IsLocalRing (L y)]

theorem center [IsLocalRing S] (u : T →ₐ[K] S)
    (hu : ∀ a, j (u a) = φ a) :
    Center L j φ (c.pt (comap u.toRingHom (IsLocalRing.closedPoint S))) := by
  let p := comap u.toRingHom (IsLocalRing.closedPoint S)
  let B := L (c.pt p)
  have h := c.marked p
  obtain ⟨_, _, ht, hl, _, _⟩ := c.marked p
  have e (a : T) : (algebraMap T B a : E) = a :=
    (IsScalarTower.algebraMap_apply T B E a).symm
  have : IsScalarTower K T B := IsScalarTower.of_algebraMap_eq fun k =>
    Subtype.ext (e (algebraMap K T k)).symm
  have hunit (b : p.asIdeal.primeCompl) : IsUnit (u b) :=
    IsLocalRing.notMem_maximalIdeal.mp b.property
  let f : B →ₐ[K] S := IsLocalization.liftAlgHom hunit
  have hf (a : T) : f (algebraMap T B a) = u a := IsLocalization.lift_eq _ _
  refine ⟨f, ⟨fun z hz => ?_⟩, ?_⟩
  · obtain ⟨b, a, hb, he⟩ := h.present z.property
    have he' : z * algebraMap T B b = algebraMap T B a := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, e, e]
      exact he
    have hn : IsUnit (u a) := by
      rw [← hf, ← he', map_mul, hf]
      exact hz.mul (hunit ⟨_, hb⟩)
    exact h.unit _ (mt (h.satisfies hb he).choose_spec.mp
      (show a ∉ p.asIdeal from IsLocalRing.notMem_maximalIdeal.mpr hn))
  · have heq : j.comp f.toRingHom = φ.comp B.val.toRingHom := by
      apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
      apply RingHom.ext
      intro a
      change j (f (algebraMap T B a)) = φ (algebraMap T B a)
      rw [hf, hu, e]
    exact fun z => DFunLike.congr_fun heq z

theorem diagonal_self_point (p : PrimeSpectrum T) (w : T ⊗[K] T) :
    w ∈ (diagonalPoint (c.le_at (c.mem_domain p)) (c.le_at (c.mem_domain p))).asIdeal ↔
      productMap (AlgHom.id K T) (AlgHom.id K T) w ∈ p.asIdeal := by
  let i := Subalgebra.inclusion (c.le_at (c.mem_domain p))
  have he : i (productMap (AlgHom.id K T) (AlgHom.id K T) w) = productMap i i w :=
    product_apply _ _ i w
  change productMap i i w ∈ IsLocalRing.maximalIdeal (L (c.pt p)) ↔ _
  rw [← he]
  exact ((c.marked p).base _).choose_spec

theorem diagonal_self :
    c.diagonal c = zeroLocus (RingHom.ker (productMap (AlgHom.id K T) (AlgHom.id K T)) :
      Set (T ⊗[K] T)) := by
  let μ := productMap (AlgHom.id K T) (AlgHom.id K T)
  let f : T →ₐ[K] T ⊗[K] T := includeLeft
  apply Set.ext
  intro q
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, _, rfl⟩
    intro a ha
    exact (c.diagonal_self_point p a).mpr ((show μ a = 0 from ha).symm ▸ p.asIdeal.zero_mem)
  · intro h
    let p := comap f.toRingHom q
    refine ⟨c.pt p, c.mem_domain p, c.mem_domain p, ?_⟩
    apply PrimeSpectrum.ext
    apply Ideal.ext
    intro w
    rw [c.diagonal_self_point]
    have hm : w - f (μ w) ∈ q.asIdeal := by
      apply h
      change μ (w - f (μ w)) = 0
      rw [map_sub, show μ (f (μ w)) = μ w from product_left _ _ _, sub_self]
    change w ∈ q.asIdeal ↔ f (μ w) ∈ q.asIdeal
    exact ⟨fun hw => by simpa only [sub_sub_cancel] using q.asIdeal.sub_mem hw hm,
      fun hw => by simpa only [sub_add_cancel] using q.asIdeal.add_mem hm hw⟩

theorem diagonal_closed : IsClosed (c.diagonal c) := by
  rw [c.diagonal_self]
  exact isClosed_zeroLocus _

end Affine
end
end Char2Atlas
