import Char2AtlasSections
import PhaseTwo.ManuscriptAtlasGerm

/-!
Affine charts and the Zariski structure sheaf inside a function field.
The coordinate input specifies which points and local rings coincide.
It supplies no section rings, coordinate changes on opens, or operators.
-/
namespace Char2Atlas
open TopologicalSpace PrimeSpectrum
open PhaseTwo.ManuscriptEmbedding.Atlas
noncomputable section
set_option autoImplicit false

variable {Y E K : Type} [TopologicalSpace Y] [Field K] [Field E] [Algebra K E]
    {L : Y → Subalgebra K E} {U V : Opens Y} {T : Subalgebra K E}

/-- The image of the localization of J at P in the common field. -/
def LocalIdeal (P J : Ideal T) (z : E) : Prop :=
  ∃ b a : T, b ∉ P ∧ z * (b : E) = a ∧ a ∈ J

theorem localIdeal_top {P : Ideal T} {z : E} : LocalIdeal P ⊤ z ↔ Germ P z :=
  ⟨fun ⟨b, a, hb, he, _⟩ => ⟨b, a, hb, he⟩,
   fun ⟨b, a, hb, he⟩ => ⟨b, a, hb, he, Submodule.mem_top⟩⟩

def denominators (J : Ideal T) (z : E) : Ideal T where
  carrier := {b | ∃ a ∈ J, z * (b : E) = a}
  zero_mem' := ⟨0, J.zero_mem, by rw [Subalgebra.coe_zero, mul_zero]⟩
  add_mem' := by
    rintro b c ⟨a, ha, h⟩ ⟨d, hd, h'⟩
    exact ⟨a + d, J.add_mem ha hd, by rw [Subalgebra.coe_add, mul_add, h, h', Subalgebra.coe_add]⟩
  smul_mem' := by
    rintro c b ⟨a, ha, h⟩
    refine ⟨c * a, J.mul_mem_left _ ha, ?_⟩
    rw [smul_eq_mul, Subalgebra.coe_mul, mul_left_comm, h, Subalgebra.coe_mul]

/-- A single power clears the denominator even for an arbitrary localized ideal. -/
theorem clear_on_basic {J : Ideal T} {z : E} {b : T}
    (h : ∀ p : PrimeSpectrum T, b ∉ p.asIdeal → LocalIdeal p.asIdeal J z) :
    ∃ n : ℕ, ∃ a ∈ J, z * (b : E) ^ n = (a : E) := by
  have hb : b ∈ (denominators J z).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    intro P hp
    by_contra hn
    obtain ⟨s, a, hs, he, ha⟩ := h ⟨P, hp.2⟩ hn
    exact hs (hp.1 (show s ∈ denominators J z from ⟨a, ha, he⟩))
  obtain ⟨n, a, ha, he⟩ := hb
  exact ⟨n, a, ha, by rw [← Subalgebra.coe_pow, he]⟩

/-- An affine open with specified local rings in E. This does not impose equivariance. -/
structure Affine (L : Y → Subalgebra K E) (T : Subalgebra K E) where
  pt : PrimeSpectrum T → Y
  emb : Topology.IsOpenEmbedding pt
  localRing : ∀ p z, z ∈ L (pt p) ↔ Germ p.asIdeal z

namespace Affine
variable (c : Affine L T)

def domain : Opens Y := ⟨Set.range c.pt, c.emb.isOpen_range⟩

theorem mem_domain (p : PrimeSpectrum T) : c.pt p ∈ c.domain := ⟨p, rfl⟩

def image (V : Opens (PrimeSpectrum T)) : Opens Y :=
  ⟨c.pt '' (V : Set (PrimeSpectrum T)), c.emb.isOpenMap _ V.isOpen⟩

theorem mem_image {W : Opens (PrimeSpectrum T)} {p : PrimeSpectrum T} :
    c.pt p ∈ c.image W ↔ p ∈ W := by
  constructor
  · rintro ⟨q, hq, he⟩
    exact c.emb.injective he ▸ hq
  · exact fun hp => ⟨p, hp, rfl⟩

def basic (b : T) : Opens Y := c.image (basicOpen b)

theorem basic_le (b : T) : c.basic b ≤ c.domain := by
  rintro x ⟨p, _, rfl⟩
  exact c.mem_domain p

theorem mem_basic {p : PrimeSpectrum T} {b : T} : c.pt p ∈ c.basic b ↔ b ∉ p.asIdeal :=
  c.mem_image

/-- In particular this includes every chart point of a nonempty overlap. -/
theorem generic_mem (p : PrimeSpectrum T) (hp : c.pt p ∈ U) : c.pt ⊥ ∈ U :=
  ((le_iff_specializes ⊥ p).mp bot_le).mem_open (U.isOpen.preimage c.emb.continuous) hp

theorem constant (s : Sec L U) {p q : PrimeSpectrum T}
    (hp : c.pt p ∈ U) (hq : c.pt q ∈ U) :
    s.val ⟨c.pt p, hp⟩ = s.val ⟨c.pt q, hq⟩ := by
  obtain ⟨V, hv, _, he⟩ := sec_locally s ⟨c.pt p, hp⟩
  obtain ⟨W, hw, _, he'⟩ := sec_locally s ⟨c.pt q, hq⟩
  let t : U := ⟨c.pt ⊥, c.generic_mem p hp⟩
  exact (he t (c.generic_mem p hv)).symm.trans (he' t (c.generic_mem q hw))

theorem base_mem (p : PrimeSpectrum T) (a : T) : (a : E) ∈ L (c.pt p) :=
  (c.localRing p a).mpr ⟨1, a, p.isPrime.one_notMem, by rw [Subalgebra.coe_one, mul_one]⟩

def base (h : U ≤ c.domain) : T →ₐ[K] Sec L U where
  toFun a := ⟨fun _ => (a : E), locally_const _, by
    intro x
    obtain ⟨p, hp⟩ := h x.property
    exact hp ▸ c.base_mem p a⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem base_apply (h : U ≤ c.domain) (a : T) (x : U) : (c.base h a).val x = a := rfl

theorem one_value (h : U ≤ c.domain) (s : Sec L U) (x y : U) : s.val x = s.val y := by
  obtain ⟨p, hp⟩ := h x.property
  obtain ⟨q, hq⟩ := h y.property
  have ep : (⟨c.pt p, hp.symm ▸ x.property⟩ : U) = x := Subtype.ext hp
  have eq : (⟨c.pt q, hq.symm ▸ y.property⟩ : U) = y := Subtype.ext hq
  rw [← ep, ← eq]
  exact c.constant s _ _

theorem base_bijective : Function.Bijective (c.base (U := c.domain) le_rfl) := by
  constructor
  · intro a b e
    exact Subtype.ext (congrArg (fun s : Sec L c.domain => s.val ⟨c.pt ⊥, c.mem_domain ⊥⟩) e)
  intro s
  let x : c.domain := ⟨c.pt ⊥, c.mem_domain ⊥⟩
  have hg (p : PrimeSpectrum T) (_ : (1 : T) ∉ p.asIdeal) :
      LocalIdeal p.asIdeal ⊤ (s.val x) := by
    rw [localIdeal_top, ← c.localRing, c.one_value le_rfl s x ⟨c.pt p, c.mem_domain p⟩]
    exact sec_mem s ⟨c.pt p, c.mem_domain p⟩
  obtain ⟨n, a, _, ha⟩ := clear_on_basic hg
  rw [Subalgebra.coe_one, one_pow, mul_one] at ha
  exact ⟨a, sec_ext fun y => ha.symm.trans (c.one_value le_rfl s x y)⟩

/-- Chart sections recover the given coordinate algebra. -/
def coordEquiv : T ≃ₐ[K] Sec L c.domain :=
  AlgEquiv.ofBijective (c.base le_rfl) c.base_bijective

theorem coord_apply (a : T) (x : c.domain) : (c.coordEquiv a).val x = a := rfl

end Affine
end
end Char2Atlas
