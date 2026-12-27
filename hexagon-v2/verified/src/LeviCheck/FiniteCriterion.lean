import LeviCheck.Leading
import CharTwo.HeightFiltration
import CharTwo.SymbolDominance

/-!
# From leading terms to a finite good filtration

Select a top weight and a single functional on its multiplicity space.
The corresponding coefficient map has target one induced module. Lifting
pure leading terms makes it onto and gives the same lifting property in
its kernel, even if several weights have the same height. This avoids
any assumption of complete reducibility or of multiplicity one.
-/
namespace LeviCheck
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false

variable {K A M B : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] [CommRing B] [Algebra K B]
  {L : AffineGroup K A} {F : L.Flag} {d : F.Data} {V : L.Representation M}

/-- Every highest vector lifts every section of the corresponding weight
with precisely the prescribed leading term. -/
def Full (d : F.Data) (V : L.Representation M) (S : Submodule K M) : Prop :=
  ∀ (μ : F.P) (v : M), v ∈ S → v ≠ 0 → d.weights.Highest V.onPoints μ v →
    ∀ r ∈ d.inducedSpace μ, ∃ x ∈ S, Leading d V μ v r x

theorem top_weight (d : F.Data) (V : L.Representation M) (S : Submodule K M)
    [Module.Finite K S] (hs : Weights.Stable V.onPoints S) (hne : S ≠ ⊥)
    (up : (d.split V).Raises) :
    ∃ μ : F.P, S ≤ d.W V (d.height μ) ∧
      ∃ v ∈ S, v ≠ 0 ∧ d.weights.Highest V.onPoints μ v := by
  classical
  let s := d.split V
  let e := Module.finBasis K S
  let U := Finset.univ.biUnion fun j => s.support (e j).val
  let E := U.filter fun i => ∃ x ∈ S, s.proj i x ≠ 0
  have mem (x : M) (hx : x ∈ S) (i : F.P) (hi : s.proj i x ≠ 0) : i ∈ E := by
    refine Finset.mem_filter.mpr ⟨?_, x, hx, hi⟩
    by_contra hn
    apply hi
    have he : x = ∑ j, e.repr ⟨x,hx⟩ j • (e j).val := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val (e.sum_repr ⟨x,hx⟩).symm
    rw [he, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hz : s.proj i (e j).val = 0 :=
      s.zero_outside (fun h => hn (Finset.mem_biUnion.mpr ⟨j,hj,h⟩))
    rw [map_smul, hz, smul_zero]
  have hn : E.Nonempty := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨i, hi⟩ := s.exists_proj hx0
    exact ⟨i, mem x hx i hi⟩
  obtain ⟨μ, hμ, hmax⟩ := E.exists_max_image d.height hn
  have hle : S ≤ d.W V (d.height μ) := by
    intro x hx g i hi
    by_contra h
    exact hi.not_ge (hmax i (mem _ (hs g x hx) i h))
  obtain ⟨x, hx, hx0⟩ := (Finset.mem_filter.mp hμ).2
  exact ⟨μ, hle, _, s.proj_mem (fun g _ => hs g) hx μ, hx0,
    s.proj_highest up (hle hx) rfl⟩

namespace Full
variable {S : Submodule K M} {μ : F.P} {f : M →ₗ[K] K}

theorem matrix_mem (down : (d.split V).Lowers) (f : M →ₗ[K] K) {x : M}
    (hx : x ∈ d.W V (d.height μ)) : (d.split V).matrix f μ x ∈ d.nabla μ :=
  ⟨⟨V.inverseCoeff (f.comp ((d.split V).proj μ)) x, funext fun g => V.inverseCoeff_ground _ g x⟩,
    fun g _ hu => (d.split V).matrix_lower down _ hx g hu,
    fun g _ ht => (d.split V).matrix_torus _ _ x g ht⟩

theorem matrix_translate (d : F.Data) (V : L.Representation M) (f : M →ₗ[K] K)
    (μ : F.P) (x : M) (g h : L.Point K) :
    (d.split V).matrix f μ (V.onPoints g x) h = (d.split V).matrix f μ x (g⁻¹*h) := by
  rw [Weights.Split.matrix_apply, Weights.Split.matrix_apply, mul_inv_rev, inv_inv,
    map_mul, mul_apply_eq_comp]

theorem ker_stable (hs : Weights.Stable V.onPoints S) (f : M →ₗ[K] K) (μ : F.P) :
    Weights.Stable V.onPoints (S ⊓ LinearMap.ker ((d.split V).matrix f μ)) := by
  intro g x hx
  refine ⟨hs g x hx.1, LinearMap.mem_ker.mpr (funext fun h => ?_)⟩
  rw [matrix_translate, LinearMap.mem_ker.mp hx.2]
  rfl

theorem ker_full (h : Full d V S) (hle : S ≤ d.W V (d.height μ)) (f : M →ₗ[K] K) :
    Full d V (S ⊓ LinearMap.ker ((d.split V).matrix f μ)) := by
  intro i v hv hn hh r hr
  have htop := d.W_weight V (hle hv.1) hh.1 hn
  obtain ⟨x, hx, hlead⟩ := h i v hv.1 hn hh r hr
  refine ⟨x, ⟨hx, LinearMap.mem_ker.mpr (funext fun g => ?_)⟩, hlead⟩
  have hz : f ((d.split V).proj μ v) = 0 := by
    have e := congrFun (LinearMap.mem_ker.mp hv.2) 1
    rwa [Weights.Split.matrix_apply, inv_one, map_one, one_apply_eq_self] at e
  rw [Weights.Split.matrix_apply, hlead.eq g⁻¹ htop, map_smul, hz, smul_zero]
  rfl

theorem matrix_onto (h : Full d V S) {v : M} (hv : v ∈ S) (hn : v ≠ 0)
    (hh : d.weights.Highest V.onPoints μ v) (hf : f v = 1) (y : d.nabla μ) :
    ∃ x ∈ S, (d.split V).matrix f μ x = y.val := by
  obtain ⟨r, hr⟩ := y.property.1
  change L.regular r = y.val at hr
  obtain ⟨x, hx, he⟩ := h μ v hv hn hh r (d.mem_inducedSpace.mpr (hr.symm ▸ y.property))
  refine ⟨x, hx, funext fun g => ?_⟩
  rw [Weights.Split.matrix_apply, he.eq g⁻¹ le_rfl, inv_inv, (d.split V).proj_same hh.1,
    map_smul, hf, smul_eq_mul, mul_one, ← hr, L.regular_apply]

variable {X : L.AlgebraAction B} {U : Submodule K B}

/-- Peel off one maximal-height induced module without losing fullness. -/
theorem step (h : Full d X.rep U) (p : d.RootGroups) (con : d.ContractsBoth)
    [Module.Finite K U] (hs : Weights.Stable X.rep.onPoints U) (hn : U ≠ ⊥) :
    ∃ U' : Submodule K B, U' < U ∧ Weights.Stable X.rep.onPoints U' ∧
      Full d X.rep U' ∧ d.GoodStep X U' U := by
  obtain ⟨up, down⟩ := con.rational X.rep
  obtain ⟨μ, hle, v, hv, hv0, hh⟩ := top_weight d X.rep U hs hn up
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hv0
  let m := (d.split X.rep).matrix f μ
  let U' := U ⊓ LinearMap.ker m
  have hlt : U' < U := by
    refine lt_of_le_of_ne inf_le_left fun e => ?_
    have hker : v ∈ LinearMap.ker m := (show v ∈ U' from e.symm ▸ hv).2
    have h0 := congrFun (LinearMap.mem_ker.mp hker) 1
    rw [show m = _ from rfl, Weights.Split.matrix_apply, inv_one, map_one, one_apply_eq_self,
      (d.split X.rep).proj_same hh.1, hf] at h0
    exact one_ne_zero h0
  let q : U →ₗ[K] d.nabla μ := (m.domRestrict U).codRestrict _
    (fun x => matrix_mem down f (hle x.property))
  have hact : ∀ g : L.Point K, ∀ x ∈ U, X.act g x ∈ U := by
    intro g x hx
    rw [← X.act_rep]
    exact hs g x hx
  refine ⟨U', hlt, ker_stable hs f μ, h.ker_full hle f, hlt.le, hact,
    Or.inr ⟨μ, p.dominant (Flag.rational_coefficients X.rep) hh hv0, q, ?_, ?_, ?_⟩⟩
  · intro y
    obtain ⟨x, hx, he⟩ := h.matrix_onto hv hv0 hh hf y
    exact ⟨⟨x,hx⟩, Subtype.ext he⟩
  · intro x
    exact ⟨fun he => ⟨x.property, LinearMap.mem_ker.mpr (congrArg Subtype.val he)⟩,
      fun hx => Subtype.ext (LinearMap.mem_ker.mp hx.2)⟩
  · intro g x
    apply Subtype.ext
    funext y
    change m (X.act g x.val) y = m x.val (g⁻¹*y)
    rw [← X.act_rep]
    exact matrix_translate _ _ _ _ _ _ _

/-- Finite-dimensional fullness gives a finite chain in the actual
ambient algebra, using the release's definition of a good step. -/
theorem chain (h : Full d X.rep U) (p : d.RootGroups) (con : d.ContractsBoth)
    [Module.Finite K U] (hs : Weights.Stable X.rep.onPoints U) :
    CharTwo.Chain (d.GoodStep X) ⊥ U := by
  suffices aux : ∀ n : ℕ, ∀ S : Submodule K B, Module.Finite K S →
      Module.finrank K S ≤ n → Weights.Stable X.rep.onPoints S → Full d X.rep S →
      CharTwo.Chain (d.GoodStep X) ⊥ S from
    aux _ U inferInstance le_rfl hs h
  intro n
  induction n with
  | zero =>
    intro S hfin hn _ _
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hn)]
    exact CharTwo.Chain.refl _
  | succ n ih =>
    intro S hfin hn hstable hfull
    by_cases hz : S = ⊥
    · rw [hz]; exact CharTwo.Chain.refl _
    obtain ⟨S', hlt, hs', hf', step⟩ := hfull.step p con hstable hz
    have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
    have hf : Module.Finite K S' :=
      Module.Finite.of_injective (Submodule.inclusion hlt.le) (Submodule.inclusion_injective hlt.le)
    exact (ih S' hf (by omega) hs' hf').snoc step

end Full
end
end LeviCheck
