import PhaseTwo.RepNormal
import PhaseTwo.RepJetNear
import PhaseTwo.BranchRank

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.Local PhaseTwo.Multiplicity PhaseTwo.Branch
set_option autoImplicit false
set_option maxHeartbeats 680000

/-- Compare degrees using a spanning family transported across a field embedding. -/
theorem rank_le_image {F E H L : Type} [Field F] [Field E] [Field H] [Field L]
    [Algebra F E] [Algebra H L] [Module.Finite F E] (θ : E →+* L)
    (hc : ∀x : F, ∃y : H, algebraMap H L y = θ (algebraMap F E x))
    (hs : ∀ M : Submodule H L, (∀y : E, θ y ∈ M) → ∀x, x ∈ M) :
    Module.finrank H L ≤ Module.finrank F E := by
  let b := Module.finBasis F E
  let u := fun k => θ (b k)
  let M := Submodule.span H (Set.range u)
  have ht : M = ⊤ := by
    apply top_unique
    intro x _
    apply hs M _ x
    intro y
    have hy : y ∈ Submodule.span F (Set.range b) := by rw [b.span_eq]; trivial
    induction hy using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨k,rfl⟩ := ha
      exact Submodule.subset_span ⟨k,rfl⟩
    | zero => rw [map_zero]; exact M.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact M.add_mem ha hb
    | smul a b _ hb =>
      obtain ⟨c,hc⟩ := hc a
      rw [Algebra.smul_def,map_mul,← hc,← Algebra.smul_def]
      exact M.smul_mem _ hb
  simpa only [Fintype.card_fin] using finrank_le_of_span_eq_top ht

variable {K A C : Type} [Field K] [CommRing A] [CommRing C]
    [Algebra K A] [Algebra K C] [IsDomain A] [IsDomain C]

/-- Étale approximation suffices for generation over any subfield containing squares. -/
theorem jet_spans [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K C]
    {H : Type} [Field H] [Algebra H (FractionRing C)]
    {f : A →ₐ[K] C} {x : C →ₐ[K] K} (hf : Function.Injective f) (hjet : JetAt f x)
    (hq : ∀ c : FractionRing C, ∃ y : H, algebraMap H (FractionRing C) y = c^2)
    (M : Submodule H (FractionRing C))
    (hm : ∀a, Degree.fieldMap f.toRingHom hf a ∈ M) :
    ∀z, z ∈ M := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap K C) 2 (by decide)
  let L := FractionRing C
  let : CharP L 2 := CharP.of_ringHom_of_ne_zero (algebraMap C L) 2 (by decide)
  let W : Submodule L (Push L 1) :=
    { carrier := {z | (Push.put 1).symm z ∈ M}
      zero_mem' := by change (Push.put 1).symm 0 ∈ M; rw [map_zero]; exact M.zero_mem
      add_mem' := by
        intro a b ha hb
        change (Push.put 1).symm (a+b) ∈ M
        rw [map_add]
        exact M.add_mem ha hb
      smul_mem' := by
        intro a b hb
        obtain ⟨y,hy⟩ := hq a
        obtain ⟨t,rfl⟩ := (Push.put 1).surjective b
        change (Push.put 1).symm (a • Push.put 1 t) ∈ M
        rw [Push.smul_put,pow_one,AddEquiv.symm_apply_apply,← hy,← Algebra.smul_def]
        exact M.smul_mem y hb }
  obtain ⟨d,hd,h⟩ := (approx_of_jet hjet).near 1
  have hn : d ≠ 0 := fun e => by rw [e,map_zero] at hd; exact zero_ne_one hd
  have ht : W = ⊤ := transfer_all hf W hm hn (by simpa only [pow_one] using h)
  intro z
  have hz : Push.put 1 z ∈ W := by rw [ht]; trivial
  exact hz

end PhaseTwo.Rep
