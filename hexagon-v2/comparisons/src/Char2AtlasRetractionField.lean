import Char2AtlasGlobal
import Char2AtlasUnique
import Char2AtlasContinuity

/-!
Recover the field map of an arbitrary stable sheaf retraction. This
converse allows the section-ring theorem to use the sheaf criterion alone.
-/
namespace Char2Atlas
open TopologicalSpace CharTwo.Vertex.FRegular
noncomputable section
set_option autoImplicit false

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {L : Y → Subalgebra K E} {T : Subalgebra K E} {I : ∀ y, Ideal (L y)}
    {U V : Opens Y} {e : ℕ}

theorem Affine.generic_lift [IsFractionRing T E] (c : Affine L T) (z : E) :
    ∃ (U : Opens Y) (h : c.pt ⊥ ∈ U) (s : Sec L U), s.val ⟨_, h⟩ = z := by
  apply c.germ_surj
  rw [c.localRing]
  obtain ⟨⟨a, b⟩, he⟩ := IsLocalization.surj (nonZeroDivisors T) z
  exact ⟨b, a, nonZeroDivisors.coe_ne_zero b, he⟩

theorem Affine.generic_pair [IsFractionRing T E] (c : Affine L T) (z w : E) :
    ∃ (U : Opens Y) (x : U) (s t : Sec L U), s.val x = z ∧ t.val x = w := by
  obtain ⟨U, hu, s, hs⟩ := c.generic_lift z
  obtain ⟨V, hv, t, ht⟩ := c.generic_lift w
  exact ⟨U ⊓ V, ⟨_, hu, hv⟩, restrict inf_le_left s, restrict inf_le_right t, hs, ht⟩

theorem pole_lift {B : ι → Subalgebra K E} {c : ∀ i, Affine L (B i)}
    (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    (h : EffectiveCartier I) (y : Y) (z : E) (hz : z ∈ poles I y) :
    ∃ (U : Opens Y) (hy : y ∈ U) (s : Tw I U), s.val ⟨y, hy⟩ = z := by
  obtain ⟨U, hy, r, hr⟩ := h y
  obtain ⟨V, hv, i, he⟩ := sec_locally r ⟨y, hy⟩
  let W : Opens Y := ⟨{x | r.val ⟨y, hy⟩ * z ∈ L x}, isOpen_regular cover _⟩
  have hw : y ∈ W := (hr.poles_iff ⟨y, hy⟩ z).mp hz
  refine ⟨V ⊓ W, ⟨hv, hw⟩, ⟨fun _ => z, locally_const _, fun x => ?_⟩, rfl⟩
  apply (hr.poles_iff ⟨x.val, i x.property.1⟩ z).mpr
  rw [he _ x.property.1]
  exact x.property.2

variable [PreirreducibleSpace Y]

namespace StableRetraction
variable (ρ : StableRetraction I e)

theorem agrees (s : Tw I U) (t : Tw I V) (x : U) (y : V) (h : s.val x = t.val y) :
    (ρ.app U s).val x = (ρ.app V t).val y := by
  obtain ⟨P, hp, i, hs⟩ := tw_locally s x
  obtain ⟨Q, hq, j, ht⟩ := tw_locally t y
  obtain ⟨z, hz, hz'⟩ := nonempty_preirreducible_inter P.isOpen Q.isOpen ⟨_, hp⟩ ⟨_, hq⟩
  let k : P ⊓ Q ≤ U := inf_le_left.trans i
  let l : P ⊓ Q ≤ V := inf_le_right.trans j
  have he : twRestrict k s = twRestrict l t := tw_ext fun u =>
    (hs ⟨_, k u.property⟩ u.property.1).trans (h.trans (ht ⟨_, l u.property⟩ u.property.2).symm)
  have hh : restrict k (ρ.app U s) = restrict l (ρ.app V t) := by
    rw [ρ.natural, ρ.natural, he]
  let a : ↥(P ⊓ Q) := ⟨z, hz, hz'⟩
  exact (constant_field _ x (Opens.inclusion k a)).trans
    ((congrArg (fun u : Sec L (P ⊓ Q) => u.val a) hh).trans
      (constant_field _ (Opens.inclusion l a) y))

theorem rational [IsFractionRing T E] (c : Affine L T) :
    ∃ D : E →+ E, FLinear e D ∧ D 1 = 1 ∧
      ∀ U (s : Tw I U) (x : U), (ρ.app U s).val x = D (s.val x) := by
  choose W hw r hr using c.generic_lift
  let f := fun z : E => (ρ.app (W z) (inclusion I (W z) (r z))).val ⟨_, hw z⟩
  have he (U : Opens Y) (s : Tw I U) (x : U) : (ρ.app U s).val x = f (s.val x) :=
    ρ.agrees _ _ x _ (hr _).symm
  let y : (⊤ : Opens Y) := ⟨c.pt ⊥, trivial⟩
  have h0 : f 0 = 0 := by
    have hh := he ⊤ 0 y
    rw [map_zero] at hh
    exact hh.symm
  have h1 : f 1 = 1 := by
    have hh := he ⊤ (inclusion I ⊤ (1 ^ (2 ^ e))) y
    rw [ρ.split, one_pow] at hh
    exact hh.symm
  have ha (z w : E) : f (z + w) = f z + f w := by
    obtain ⟨V, x, a, b, rfl, rfl⟩ := c.generic_pair z w
    have hh := he V (inclusion I V a + inclusion I V b) x
    rw [map_add, Subalgebra.coe_add, Pi.add_apply, he, he] at hh
    exact hh.symm
  refine ⟨⟨⟨f, h0⟩, ha⟩, ?_, h1, he⟩
  intro z w
  obtain ⟨V, x, a, b, rfl, rfl⟩ := c.generic_pair z w
  have hh := he V ((a ^ (2 ^ e)) • inclusion I V b) x
  rw [ρ.linear, Subalgebra.coe_mul, Pi.mul_apply, he] at hh
  change f (a.val x ^ (2 ^ e) * b.val x) = _
  have hpow : (a ^ (2 ^ e)).val x = a.val x ^ (2 ^ e) := by
    rw [Subalgebra.coe_pow, Pi.pow_apply]
  rw [← hpow]
  exact hh.symm

end StableRetraction

theorem retraction_field {B : ι → Subalgebra K E} [∀ i, IsFractionRing (B i) E]
    {c : ∀ i, Affine L (B i)} (cover : ∀ y, ∃ i, y ∈ (c i).domain) (y₀ : Y)
    (h : CartierRetractions L) (hi : EffectiveCartier I) :
    ∃ (e : ℕ) (D : E →+ E), 0 < e ∧ FLinear e D ∧ D 1 = 1 ∧
      ∀ y, ∀ z ∈ poles I y, D z ∈ L y := by
  obtain ⟨i, _⟩ := cover y₀
  obtain ⟨e, he, ⟨ρ⟩⟩ := h _ hi
  obtain ⟨D, hd, h1, hv⟩ := ρ.rational (c i)
  refine ⟨e, D, he, hd, h1, ?_⟩
  intro y z hz
  obtain ⟨U, hy, s, rfl⟩ := pole_lift cover hi y z hz
  rw [← hv]
  exact sec_mem _ ⟨_, hy⟩

end
end Char2Atlas
