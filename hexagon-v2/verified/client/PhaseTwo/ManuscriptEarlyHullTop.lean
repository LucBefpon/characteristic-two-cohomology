import PhaseTwo.HeightKernelTop
import CharTwo.SymbolNormal
import CharTwo.SymbolBox

/-! # Highest weight spaces of arbitrary rational modules in Lemma 3.1 -/

namespace PhaseTwo.Manuscript.Hull
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol PhaseTwo.HeightKernel CharTwo.ExtensionA204.OrbitAndOrdinary
open scoped TensorProduct DirectSum
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {V : G.Representation M} {Z : G.Representation N}
    {P Q S T U : Submodule K M} {a b : F.P} {m n : ℤ} {x y : M}

abbrev Highest (d : F.Data) (V : G.Representation M) (a : F.P) :=
  topWeight d V ⊤ a

abbrev Label (d : F.Data) (m : ℤ) := {i : F.P // d.height i = m}

/-- The projected matrix coefficient before testing against a functional. -/
def value (d : F.Data) (V : G.Representation M) (a : F.P) (g : G.Point K) :
    M →ₗ[K] M := (d.split V).proj a ∘ₗ V.onPoints g⁻¹

theorem value_highest (hx : x ∈ d.W V (d.height a)) (g : G.Point K) :
    value d V a g x ∈ Highest d V a := by
  have hm := (d.split V).level_stable _ g⁻¹ _ hx
  exact ⟨⟨Submodule.mem_top, (d.split V).proj_mem
    (fun t _ => (d.split V).level_stable _ t) hm a⟩, (d.split V).weight_proj _ _⟩

theorem value_one (hx : x ∈ d.weight V a) : value d V a 1 x = x := by
  rw [value,LinearMap.comp_apply,inv_one,map_one,one_apply_eq_self,(d.split V).proj_same hx]

theorem value_act (g h : G.Point K) (x : M) :
    value d V a h (V.onPoints g x) = value d V a (g⁻¹*h) x := by
  rw [value,value,LinearMap.comp_apply,LinearMap.comp_apply,mul_inv_rev,inv_inv,
    map_mul,mul_apply_eq_comp]

theorem value_support (d : F.Data) (V : G.Representation M) (x : M) :
    ∃ s : Finset F.P, ∀ a ∉ s, ∀ g, value d V a g x = 0 := by
  let e := Module.Basis.ofVectorSpace K A
  obtain ⟨S,hs⟩ := Bar.FiniteGroup.slices_finite e (V.coact x)
  let v := fun i => Bar.FiniteGroup.slice (e.coord i) (V.coact x)
  refine ⟨S.biUnion fun i => (d.split V).support (v i),fun a ha g => ?_⟩
  change (d.split V).proj a (Bar.FiniteGroup.slice (g⁻¹).eval.toLinearMap (V.coact x)) = 0
  rw [← hs S (Finset.Subset.refl S),map_sum,map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Bar.FiniteGroup.slice_simple,map_smul]
  have hn : a ∉ (d.split V).support (v i) := fun h => ha (Finset.mem_biUnion.mpr ⟨i,hi,h⟩)
  exact (congrArg (_ • ·) ((d.split V).zero_outside hn)).trans (smul_zero _)

theorem value_prev (hx : x ∈ d.W V (m-1)) (i : Label d m) (g : G.Point K) :
    value d V i.val g x = 0 :=
  hx g⁻¹ i.val (show m-1 < d.height i.val by rw [i.property]; omega)

theorem prev_iff (hx : x ∈ d.W V m) :
    x ∈ d.W V (m-1) ↔ ∀ i : Label d m, ∀ g, value d V i.val g x = 0 := by
  constructor
  · exact fun h => value_prev h
  intro h g i hi
  change m-1 < d.height i at hi
  rcases eq_or_ne (d.height i) m with he | he
  · have h' := h ⟨i,he⟩ g⁻¹
    rw [value,LinearMap.comp_apply,inv_inv] at h'
    exact h'
  · exact hx g i (show m < d.height i by omega)

variable [CharP K 2] [Algebra.FiniteType K A]

theorem highest_mem (red : G.Reductive) (hx : d.weights.Highest V.onPoints a x) :
    x ∈ d.W V (d.height a) := by
  let q := d.orderSectionData red
  have down := ((q.parameters.contracts q.positive).rational V).2
  intro g b hb
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  let φ := f.comp ((d.split V).proj b)
  have hz : V.inverseCoeff φ x = 0 := by
    apply q.big.opposite_dense
    intro u hu t ht w hw
    change (u⁻¹ * t⁻¹ * w⁻¹).eval (V.inverseCoeff φ x) = 0
    rw [V.inverseCoeff_ground,mul_inv_rev,mul_inv_rev,inv_inv,inv_inv,inv_inv,
      map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,hx.2 u hu]
    obtain ⟨s,rfl⟩ := ht
    rw [(d.eig_iff V).mp hx.1 s,map_smul,map_smul]
    have he := down w hw a x hx.1 b hb.le
    rw [map_sub,sub_eq_zero,(d.split V).proj_other
      (show b ≠ a by rintro rfl; exact lt_irrefl _ hb) hx.1] at he
    rw [LinearMap.comp_apply,he,map_zero,smul_zero]
  have he := V.inverseCoeff_ground φ g⁻¹ x
  rw [inv_inv,hz,map_zero] at he
  exact he.symm

theorem highest_iff (red : G.Reductive) :
    x ∈ Highest d V a ↔ d.weights.Highest V.onPoints a x := by
  refine ⟨fun h => ?_,fun h => ⟨⟨Submodule.mem_top, highest_mem red h⟩,h.1⟩⟩
  let q := d.orderSectionData red
  have hh := (d.split V).proj_highest ((q.parameters.contracts q.positive).rational V).1
    h.1.2 (show d.height a = _ from rfl)
  rwa [(d.split V).proj_same h.2] at hh

theorem section_mem (red : G.Reductive) (hx : x ∈ d.W V (d.height a)) (f : M →ₗ[K] K) :
    (fun g => f (value d V a g x)) ∈ d.nabla a := by
  let q := d.orderSectionData red
  exact matrix_mem ((q.parameters.contracts q.positive).rational V).2 bot_le
    (relative_zero.mpr hx)

theorem highest_dominant (red : G.Reductive) (hx : x ∈ Highest d V a) (hn : x ≠ 0) :
    d.Dominant a := by
  let q := d.orderSectionData red
  apply induced_dominant q.big q.parameters (q.parameters.contracts q.positive)
  intro hz
  apply hn
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  have h := section_mem red hx.1.2 f
  change (fun g => f (value d V a g x)) ∈ G.Induced d.weights a at h
  rw [hz, Submodule.mem_bot] at h
  have he := congrFun h 1
  rw [value_one hx.2] at he
  exact he

theorem negative (red : G.Reductive) (d : F.Data) (V : G.Representation M) (hm : m < 0) :
    d.W V m = ⊥ := by
  let q := d.orderSectionData red
  by_contra hn
  obtain ⟨a,x,hx,hne,h⟩ := (d.split V).highest
    ((q.parameters.contracts q.positive).rational V).1 ((d.split V).level_stable m)
    (m := m) (fun _ hh => (d.split V).bound hh) hn
  have hle := d.W_weight V hx h.1 hne
  have ha := highest_dominant red ((highest_iff red).mpr h) hne
  have h0 : 0 ≤ d.height a := by
    rw [d.height_sum]
    exact Finset.sum_nonneg ha
  exact hm.not_ge (h0.trans hle)

end
end PhaseTwo.Manuscript.Hull
