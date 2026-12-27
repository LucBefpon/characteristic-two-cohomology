import Char2AtlasGivenSheaf
import Char2AtlasBaseAction

/-!
Ordinary affine localizations on the given sheaf suffice. This treats
affine charts and an open subset of Spec R in the same argument.
-/
namespace Char2Atlas.GivenSheaf
open TopologicalSpace PrimeSpectrum
noncomputable section
set_option autoImplicit false

variable {K E R Y : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [CommRing R] [Algebra K R] [Algebra R E] [IsScalarTower K R E]
    {U O : Opens Y} {P : GivenSheaf K E Y}

structure Patch (P : GivenSheaf K E Y) (R : Type) [CommRing R] [Algebra K R] [Algebra R E]
    (O : Opens Y) where
  pt : O → PrimeSpectrum R
  emb : Topology.IsOpenEmbedding pt
  coord : R →ₐ[K] P.obj O
  value : ∀ h : (O : Set Y).Nonempty, ∀ a : R, P.gen h (coord a) = algebraMap R E a
  principal : ∀ b : R, (basicOpen b : Set (PrimeSpectrum R)) ⊆ Set.range pt →
    letI := ((P.res (overBasic_le emb b)).comp coord).toRingHom.toAlgebra
    IsLocalization.Away b (P.obj (overBasic emb b))

namespace Patch
variable (c : P.Patch R O)

omit [Algebra K R] [Algebra R E] [IsScalarTower K R E] in
theorem basis {pt : O → PrimeSpectrum R} (emb : Topology.IsOpenEmbedding pt)
    (x : O) (hx : x.val ∈ U) :
    ∃ b : R, b ∉ (pt x).asIdeal ∧ overBasic emb b ≤ U ∧
      (basicOpen b : Set (PrimeSpectrum R)) ⊆ Set.range pt := by
  let W : Set O := Subtype.val ⁻¹' (U : Set Y)
  have hW := emb.isOpenMap W (U.isOpen.preimage continuous_subtype_val)
  obtain ⟨_, ⟨b, rfl⟩, hb, h⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show pt x ∈ pt '' W from ⟨x, hx, rfl⟩) hW
  refine ⟨b, hb, ?_, h.trans (Set.image_subset_range _ _)⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨q, hq, he⟩ := h hz
  exact (emb.injective he) ▸ (show q.val ∈ U from hq)

def atBasic (b : R) : R →ₐ[K] P.obj (overBasic c.emb b) :=
  (P.res (overBasic_le c.emb b)).comp c.coord

omit [IsScalarTower K R E] in
theorem eval_basic (b : R) (h : (overBasic c.emb b : Set Y).Nonempty) (a : R) :
    P.gen h (c.atBasic b a) = algebraMap R E a :=
  (P.compat _ h (c.coord a)).trans (c.value _ a)

omit [IsScalarTower K R E] in
theorem present (b : R) (hb : (basicOpen b : Set (PrimeSpectrum R)) ⊆ Set.range c.pt)
    (s : P.obj (overBasic c.emb b)) :
    ∃ n : ℕ, ∃ a : R, IsUnit (c.atBasic b (b ^ n)) ∧
      s * c.atBasic b (b ^ n) = c.atBasic b a := by
  let := (c.atBasic b).toRingHom.toAlgebra
  let : IsLocalization.Away b (P.obj (overBasic c.emb b)) := c.principal b hb
  obtain ⟨n, a, he⟩ := IsLocalization.Away.surj b s
  have hu := IsLocalization.Away.algebraMap_pow_isUnit (S := P.obj (overBasic c.emb b)) b n
  rw [← map_pow] at he hu
  exact ⟨n, a, hu, he⟩

variable [IsFractionRing R E]

omit [IsScalarTower K R E] in
theorem gen_injective (b : R) (hb : (basicOpen b : Set (PrimeSpectrum R)) ⊆ Set.range c.pt)
    (h : (overBasic c.emb b : Set Y).Nonempty) : Function.Injective (P.gen h) := by
  intro s t hst
  obtain ⟨n, a, hu, he⟩ := c.present b hb (s - t)
  have ha : a = 0 := by
    apply IsFractionRing.injective R E
    rw [← c.eval_basic b h a, ← he, map_mul, map_sub, hst, sub_self, zero_mul, map_zero]
  rw [ha, map_zero] at he
  exact sub_eq_zero.mp (hu.mul_right_cancel (he.trans (zero_mul _).symm))

omit [IsScalarTower K R E] in
theorem liftFraction (x : O) {a b : R} {z : E} (hb : b ∉ (c.pt x).asIdeal)
    (he : z * algebraMap R E b = algebraMap R E a) : z ∈ P.stalks x.val := by
  obtain ⟨f, hf, _, him⟩ := basis c.emb x x.property
  let d := f * b
  let W := overBasic c.emb d
  have hw : x.val ∈ W := ⟨x, (c.pt x).isPrime.mul_notMem hf hb, rfl⟩
  have hd : (basicOpen d : Set (PrimeSpectrum R)) ⊆ Set.range c.pt :=
    fun _ h => him (basicOpen_mul_le_left f b h)
  let := (c.atBasic d).toRingHom.toAlgebra
  let : IsLocalization.Away d (P.obj W) := c.principal d hd
  have hu : IsUnit (c.atBasic d b) :=
    IsLocalization.Away.isUnit_of_dvd (S := P.obj W) d (dvd_mul_left b f)
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  refine ⟨W, hw, c.atBasic d a * v, ?_⟩
  have hn : algebraMap R E b ≠ 0 :=
    mt IsFractionRing.to_map_eq_zero_iff.mp (fun e => hb (e.symm ▸ (c.pt x).asIdeal.zero_mem))
  apply mul_right_cancel₀ hn
  rw [he]
  exact (congrArg (fun z => P.gen ⟨x.val, hw⟩ (c.atBasic d a * v) * z)
    (c.eval_basic d ⟨x.val, hw⟩ b).symm).trans (by
      rw [← map_mul, mul_assoc, hv, mul_one]
      exact c.eval_basic _ _ _)

theorem stalk_eq (x : O) : P.stalks x.val = Base.rings K R E (c.pt x) := by
  ext z
  rw [Base.mem_iff]
  refine ⟨?_, fun ⟨_, _, hb, he⟩ => c.liftFraction x hb he⟩
  rintro ⟨U, hu, t, rfl⟩
  obtain ⟨b, hb, i, him⟩ := basis c.emb x hu
  obtain ⟨n, a, _, he⟩ := c.present b him (P.res i t)
  have h : (overBasic c.emb b : Set Y).Nonempty := ⟨x.val, x, hb, rfl⟩
  refine ⟨b ^ n, a, (c.pt x).asIdeal.primeCompl.pow_mem hb n, ?_⟩
  have ha := congrArg (P.gen h) he
  rw [map_mul, P.compat, c.eval_basic, c.eval_basic] at ha
  exact ha

def identification : Identification P.stalks (Base.rings K R E) O :=
  ⟨c.pt, c.emb, c.stalk_eq⟩

end Patch
end
end Char2Atlas.GivenSheaf
