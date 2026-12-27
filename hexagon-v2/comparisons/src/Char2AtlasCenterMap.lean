import Char2AtlasGenericMap
import Char2AtlasMapLoci

/-! Glue varying local centers to an actual morphism of locally ringed spaces. -/
namespace Char2Atlas
open TopologicalSpace
noncomputable section
set_option autoImplicit false

variable {K E Q H Y Z ι κ : Type} [Field K] [Field E] [Algebra K E] [Field Q] [Algebra K Q]
    [CommRing H] {j : Q →+* H} {φ : E →+* H} [TopologicalSpace Y] [TopologicalSpace Z]
    {M : Z → Subalgebra K Q} {L : Y → Subalgebra K E} {f : Z → Y}

theorem SameScalars.continuous (h : SameScalars K j φ) (hj : Function.Injective j)
    [PreirreducibleSpace Y] [∀ y, IsLocalRing (L y)] [∀ z, IsLocalRing (M z)]
    {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E] [∀ i, Algebra.FiniteType K (T i)]
    {c : ∀ i, Affine L (T i)} (sep : ClosedDiagonal c) (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    {A : κ → Subalgebra K Q} {d : ∀ i, Affine M (A i)} (source : ∀ x, ∃ i, x ∈ (d i).domain)
    (hc : ∀ x, Center L (j.comp (M x).val.toRingHom) φ (f x)) :
    Continuous f := by
  have openChart (i : ι) : IsOpen (f ⁻¹' ((c i).domain : Set Y)) := by
    obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := K) (A := T i)
    have he : f ⁻¹' ((c i).domain : Set Y) =
        ⋂ a ∈ s, {x | (a : E) ∈ h.regular M x} := by
      ext x
      rw [Set.mem_preimage, SetLike.mem_coe, h.landing hj sep cover x (hc x) i, Set.mem_iInter₂]
      refine ⟨fun ht a _ => ht a.property, fun hx => ?_⟩
      have hh : Algebra.adjoin K (s : Set (T i)) ≤ (h.regular M x).comap (T i).val :=
        Algebra.adjoin_le fun a ha => hx a ha
      rw [hs] at hh
      exact fun a ha => hh (show (⟨a, ha⟩ : T i) ∈ (⊤ : Subalgebra K (T i)) from trivial)
    rw [he]
    exact isOpen_biInter_finset fun _ _ => h.isOpen_regular source _
  apply continuous_def.mpr
  intro U hU
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨i, p, hp⟩ := cover (f x)
  have hp' : (c i).pt p ∈ (⟨U, hU⟩ : Opens Y) := hp.symm ▸ (show f x ∈ U from hx)
  obtain ⟨b, hb, hi⟩ := (c i).smaller hp'
  have he : f ⁻¹' ((c i).basic b : Set Y) =
      (f ⁻¹' ((c i).domain : Set Y)) ∩ {x | (b : E)⁻¹ ∈ h.regular M x} :=
    Set.ext fun z => h.basic (c := c) hj z (hc z) i b (ne_zero_of_avoids hb)
  refine ⟨f ⁻¹' ((c i).basic b : Set Y), fun _ h' => hi h', ?_, ?_⟩
  · rw [he]
    exact (openChart i).inter (h.isOpen_regular source _)
  · change f x ∈ (c i).basic b
    exact hp ▸ (c i).mem_basic.mpr hb

/-- No continuity of the individual germs as a family is assumed.
Agreement in the common field and injectivity give it. -/
theorem ringed_of_centers (hj : Function.Injective j) (hf : Continuous f)
    (hc : ∀ x, Center L (j.comp (M x).val.toRingHom) φ (f x)) :
    ∃ F : RingedMap L M, F.pt = f ∧
      ∀ U (s : Sec L U) (x : Z) (hx : F.pt x ∈ U),
        j ((F.app U s).val ⟨x, hx⟩) = φ (s.val ⟨F.pt x, hx⟩) := by
  choose u hu he using hc
  let v (U : Opens Y) (s : Sec L U) (x : preimage hf U) : E := s.val ⟨f x.val, x.property⟩
  let r (U : Opens Y) (s : Sec L U) (x : preimage hf U) : Q :=
    u x.val (germ L ⟨f x.val, x.property⟩ s)
  have hr (U : Opens Y) (s : Sec L U) (x : preimage hf U) : j (r U s x) = φ (v U s x) :=
    he _ _
  have hl (U : Opens Y) (s : Sec L U) : Locally (r U s) := by
    intro x
    obtain ⟨W, hw, i, hs⟩ := sec_locally s ⟨f x.val, x.property⟩
    refine ⟨preimage hf W, hw, preimage_le hf i, fun y hy => hj ?_⟩
    rw [hr, hr]
    exact congrArg φ (hs ⟨f y.val, y.property⟩ hy)
  let a (U : Opens Y) : Sec L U →ₐ[K] Sec M (preimage hf U) := {
    toFun s := ⟨r U s, hl U s, fun x => (u x.val (germ L ⟨f x.val, x.property⟩ s)).property⟩
    map_zero' := sec_ext fun x => congrArg Subtype.val (map_zero (u x.val))
    map_one' := sec_ext fun x => congrArg Subtype.val (map_one (u x.val))
    map_add' s t := sec_ext fun x => congrArg Subtype.val (map_add (u x.val)
      (germ L ⟨f x.val, x.property⟩ s) (germ L ⟨f x.val, x.property⟩ t))
    map_mul' s t := sec_ext fun x => congrArg Subtype.val (map_mul (u x.val)
      (germ L ⟨f x.val, x.property⟩ s) (germ L ⟨f x.val, x.property⟩ t))
    commutes' k := sec_ext fun x => congrArg Subtype.val ((u x.val).commutes k) }
  exact ⟨⟨f, hf, a, fun _ _ => rfl, fun _ x _ _ h => (hu x).map_nonunit _ h⟩, rfl,
    fun U s x hx => hr U s ⟨x, hx⟩⟩

end
end Char2Atlas
