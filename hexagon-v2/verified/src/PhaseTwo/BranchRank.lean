import PhaseTwo.BranchPowers
import PhaseTwo.BranchDimension
import CharTwo.DegreeFrobenius

/-!
# Approximation forces a zero-dimensional generic fiber

Pass the relative Frobenius generators to the two function fields.
A square basis downstairs spans upstairs over the upstairs squares.
-/
namespace PhaseTwo.Branch
open CharTwo CharTwo.Local CharTwo.OrbitOpen PhaseTwo.Multiplicity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R B : Type} [Field K] [CommRing R] [CommRing B] [Algebra K R] [Algebra K B]

omit [Algebra K R] [Algebra K B] in
theorem transfer_span [CharP R 2] [CharP B 2] (g : R →+* B) (t : Set (Push R 1))
    {z : Push R 1} (hz : z ∈ Submodule.span R t) :
    Push.put 1 (g ((Push.put 1).symm z)) ∈
      Submodule.span B ((fun x : Push R 1 => Push.put 1 (g ((Push.put 1).symm x))) '' t) := by
  induction hz using Submodule.span_induction with
  | mem x h => exact Submodule.subset_span ⟨x,h,rfl⟩
  | zero => rw [map_zero,map_zero,map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add,map_add,map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    obtain ⟨b,rfl⟩ := (Push.put 1).surjective x
    rw [Push.smul_put,AddEquiv.symm_apply_apply,map_mul,map_pow,← Push.smul_put]
    exact Submodule.smul_mem _ (g a) hx

variable [IsDomain R] [IsDomain B] {f : R →ₐ[K] B}

section
variable [CharP B 2] [CharP (FractionRing B) 2]

theorem transfer_image (hi : Function.Injective f) (W : Submodule (FractionRing B)
    (Push (FractionRing B) 1))
    (h : ∀ a, Push.put 1 (Degree.fieldMap f.toRingHom hi a) ∈ W)
    (b : B) (hb : Push.put 1 b ∈ imageSpan f 1) :
    Push.put 1 (algebraMap B (FractionRing B) b) ∈ W := by
  let t := Set.range fun r => Push.put 1 (f r)
  have hle : Submodule.span (FractionRing B) ((fun x : Push B 1 =>
      Push.put 1 (algebraMap B (FractionRing B) ((Push.put 1).symm x))) '' t) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,⟨a,rfl⟩,rfl⟩
    have ht := h (algebraMap R (FractionRing R) a)
    rw [Degree.fieldMap_apply] at ht
    exact ht
  exact hle (transfer_span (algebraMap B (FractionRing B)) t hb)

theorem transfer_all (hi : Function.Injective f) (W : Submodule (FractionRing B)
    (Push (FractionRing B) 1))
    (h : ∀ a, Push.put 1 (Degree.fieldMap f.toRingHom hi a) ∈ W)
    {d : B} (hd : d ≠ 0) (hs : ∀ b, Push.put 1 (d^2*b) ∈ imageSpan f 1) : W = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨x,rfl⟩ := (Push.put 1).surjective z
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective B x
  let l := algebraMap B (FractionRing B)
  have hb' : l b ≠ 0 := (map_ne_zero_iff l (IsFractionRing.injective _ _)).mpr
    (nonZeroDivisors.ne_zero hb)
  have hd' : l d ≠ 0 := (map_ne_zero_iff l (IsFractionRing.injective _ _)).mpr hd
  have hh := transfer_image hi W h _ (hs (a*b))
  have hh' := W.smul_mem (l d * l b)⁻¹ hh
  rw [Push.smul_put,pow_one] at hh'
  have he : (l d * l b)⁻¹ ^ 2 * l (d^2*(a*b)) = l a / l b := by
    rw [map_mul,map_pow,map_mul]
    field_simp
  exact he ▸ hh'
end

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K R] [Algebra.FiniteType K B]
    {v : B →ₐ[K] K}

theorem Approx.dim_le_of_injective (h : Approx f v) (hi : Function.Injective f) :
    ringKrullDim B ≤ ringKrullDim R := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap K R) 2 (by decide)
  let := CharP.of_ringHom_of_ne_zero (algebraMap K B) 2 (by decide)
  let L := FractionRing R
  let M := FractionRing B
  let : CharP L 2 := CharP.of_ringHom_of_ne_zero (algebraMap R L) 2 (by decide)
  let : CharP M 2 := CharP.of_ringHom_of_ne_zero (algebraMap B M) 2 (by decide)
  obtain ⟨n,hn⟩ := affine_dim K R
  obtain ⟨m,hm⟩ := affine_dim K B
  have hn' : Module.finrank L (Push L 1) = 2^n := Degree.frobenius_rank K L hn
  have hm' : Module.finrank M (Push M 1) = 2^m := Degree.frobenius_rank K M hm
  let : Module.Finite L (Push L 1) :=
    Module.finite_of_finrank_pos (by rw [hn']; positivity)
  let b := Module.finBasis L (Push L 1)
  let g := Degree.fieldMap f.toRingHom hi
  let w := fun j => Push.put 1 (g ((Push.put 1).symm (b j)))
  let W := Submodule.span M (Set.range w)
  obtain ⟨d,hd,hs⟩ := h.near 1
  have hd' : d ≠ 0 := fun hz => zero_ne_one ((map_zero v).symm.trans (hz ▸ hd))
  have he : W = ⊤ := by
    refine transfer_all hi W ?_ hd' hs
    intro a
    have hz : Push.put 1 a ∈ Submodule.span L (Set.range b) := by rw [b.span_eq]; trivial
    have ht := transfer_span g (Set.range b) hz
    rw [← Set.range_comp] at ht
    exact ht
  have hle : Module.finrank M W ≤ Fintype.card (Fin (Module.finrank L (Push L 1))) :=
    finrank_range_le_card w
  rw [he,finrank_top,Fintype.card_fin,hm',hn'] at hle
  rw [hm,hn]
  exact Nat.cast_le.mpr ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle)

omit [IsDomain R] in
theorem Approx.dim_le (h : Approx f v) : ringKrullDim B ≤ ringKrullDim f.range := by
  let : Algebra.FiniteType K f.range :=
    Algebra.FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have ha : Approx f.range.val v := h.factor (p := f.rangeRestrict) rfl
  exact ha.dim_le_of_injective Subtype.val_injective

omit [IsDomain R] in
theorem Approx.upper (h : Approx f v) : ringKrullDim B ≤ ringKrullDim R :=
  h.dim_le.trans (ringKrullDim_le_of_surjective f.rangeRestrict.toRingHom
    f.rangeRestrict_surjective)

theorem Approx.injective (h : Approx f v) (hd : ringKrullDim R ≤ ringKrullDim B) :
    Function.Injective f := by
  by_contra hn
  have hn' : ¬ Function.Injective f.rangeRestrict :=
    fun hi => hn (fun _ _ he => hi (Subtype.ext he))
  exact (dim_drop f.rangeRestrict_surjective hn').not_ge (hd.trans h.dim_le)

end
end PhaseTwo.Branch

