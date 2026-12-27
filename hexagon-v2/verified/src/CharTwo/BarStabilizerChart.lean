import CharTwo.BarStabilizerDirections

/-!
# Tangent coordinates on a nonempty open subset

The regular functions selected over the square subfield determine every
derivation at each rational point of a common principal open set.  Target
modules are arbitrary vector spaces, as required for a lifting argument
through arbitrary square-zero ideals.
-/

namespace CharTwo.Stabilizer
noncomputable section
set_option autoImplicit false

variable {K B M ι : Type} [Field K] [CommRing B] [Algebra K B]
    [AddCommGroup M] [Module K M]

def Tangent (z : B →ₐ[K] K) (d : B →ₗ[K] M) : Prop :=
  ∀ a b, d (a * b) = z a • d b + z b • d a

/-- Values on a family of functions detect all tangent vectors, including
tangent vectors with coefficients in a square-zero ideal. -/
def Determines (z : B →ₐ[K] K) (x : ι → B) : Prop :=
  ∀ (N : Type) [AddCommGroup N] [Module K N] (d : B →ₗ[K] N), Tangent z d →
    (∀ i, d (x i) = 0) → d = 0

theorem Determines.pull {z : B →ₐ[K] K} {x : ι → B} {f : B →ₐ[K] B}
    (h : Determines (z.comp f) x) (hf : Function.Surjective f) :
    Determines z (f ∘ x) := by
  intro N _ _ d hd hx
  have he : d.comp f.toLinearMap = 0 := by
    apply h N _ _ hx
    intro a b
    change d (f (a * b)) = z (f a) • d (f b) + z (f b) • d (f a)
    rw [map_mul, hd]
  apply LinearMap.ext
  intro a
  obtain ⟨b, rfl⟩ := hf a
  exact DFunLike.congr_fun he b

variable {z : B →ₐ[K] K} {d : B →ₗ[K] M}

theorem Tangent.one (hd : Tangent z d) : d 1 = 0 := by
  have e := hd 1 1
  rw [one_mul, map_one z, one_smul] at e
  exact add_eq_left.mp e.symm

def Tangent.ker (hd : Tangent z d) : Subalgebra K B where
  carrier := {b | d b = 0}
  algebraMap_mem' c := by
    change d (algebraMap K B c) = 0
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hd.one, smul_zero]
  zero_mem' := map_zero d
  one_mem' := hd.one
  add_mem' := by
    intro a b ha hb
    change d (a+b) = 0
    rw [map_add, show d a = 0 from ha, show d b = 0 from hb, add_zero]
  mul_mem' := by
    intro a b ha hb
    change d (a*b) = 0
    rw [hd, show d a = 0 from ha, show d b = 0 from hb, smul_zero, smul_zero, add_zero]

theorem Tangent.small_le [CharP K 2] (hd : Tangent z d) {s : Finset B}
    (hx : ∀ i : s, d i.val = 0) : small K s ≤ hd.ker := by
  apply Algebra.adjoin_le
  rintro a (⟨b, rfl⟩ | ha)
  · change d (b ^ 2) = 0
    rw [pow_two, hd, ← add_smul, CharTwo.add_self_eq_zero, zero_smul]
  · exact hx ⟨a, ha⟩

variable [IsDomain B]

theorem denominator {s : Finset B} (h : generated K (FractionRing B) s = ⊤) (b : B) :
    ∃ a : B, a ≠ 0 ∧ a ∈ small K s ∧ b * a ∈ small K s := by
  have hm : algebraMap B (FractionRing B) b ∈ generated K (FractionRing B) s := by
    rw [h]
    exact Subfield.mem_top _
  obtain ⟨c, a, ha, he⟩ := generated_fraction K (FractionRing B) hm
  have hne : algebraMap B (FractionRing B) a.val ≠ 0 :=
    mt IsFractionRing.to_map_eq_zero_iff.mp ha
  have eq : b * a.val = c.val :=
    IsFractionRing.injective B (FractionRing B)
      ((map_mul _ _ _).trans ((eq_div_iff hne).mp he))
  exact ⟨a.val, ha, a.property, eq.symm ▸ c.property⟩

variable [Algebra.FiniteType K B] [CharP K 2]

theorem open_determines {s : Finset B} (h : generated K (FractionRing B) s = ⊤) :
    ∃ a : B, a ≠ 0 ∧ ∀ z : B →ₐ[K] K, z a ≠ 0 → Determines z (Subtype.val : s → B) := by
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := K) (A := B)
  choose c hc hmem hm using denominator h
  refine ⟨∏ b ∈ t, c b, Finset.prod_ne_zero_iff.mpr (fun b _ => hc b), ?_⟩
  intro z hz N _ _ D hD hx
  rw [map_prod, Finset.prod_ne_zero_iff] at hz
  have hker := hD.small_le hx
  have hall : ⊤ ≤ hD.ker := by
    rw [← ht]
    apply Algebra.adjoin_le
    intro b hb
    have he : D (b * c b) = 0 := hker (hm b)
    rw [hD, show D (c b) = 0 from hker (hmem b), smul_zero, zero_add] at he
    exact (smul_eq_zero.mp he).resolve_left (hz b hb)
  exact LinearMap.ext (fun b => hall (show b ∈ (⊤ : Subalgebra K B) from trivial))

theorem chart (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] [Algebra K B]
    [Algebra.FiniteType K B] {D : ℕ} (hd : ringKrullDim B = D) :
    ∃ (s : Finset B) (a : B), s.card ≤ D ∧ a ≠ 0 ∧
      ∀ z : B →ₐ[K] K, z a ≠ 0 → Determines z (Subtype.val : s → B) := by
  obtain ⟨s, hs, he⟩ := generic_generators K (FractionRing B) hd
  obtain ⟨a, ha, h⟩ := open_determines he
  exact ⟨s, a, hs, ha, h⟩

end

end CharTwo.Stabilizer
