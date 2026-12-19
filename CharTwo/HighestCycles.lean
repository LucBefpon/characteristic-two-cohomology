import CharTwo.HighestMonoid
import CharTwo.Main
import CharTwo.DerivedAction
import CharTwo.SymbolSLRoots
import CharTwo.SymbolPGLWeights

/-!
# Highest-line cycles, `eq:highest`, and the rank-one illustration (Proposition 10.7, part 3)

For every connected reductive group `G` over an algebraically closed field `K` of
characteristic two, every flag `F : G.Flag`, every `d : F.Data`, and every compatible
cascade choice `r : d.CascadeParameters`:

1. **`Λ_K_even_iff`**: `Λ_K ∩ 2P = 2Λ` (`χ ∈ Λ_K d` satisfies `∃ μ, χ = μ + μ` iff
   `∃ lam : d.Λ, χ = lam + lam`), and `qbuGenerator (lam + lam) = initialForm lam`.
2. **`QBUCycles F`** (`Q_B^U ⊓ ker G.polyD.d`): Projection to cohomology induces `K`-algebra
   isomorphisms **`highestCyclesEquivH : QBUCycles F ≃ₐ[K] G.cupAction.upperFixed F`** and
   **`highestCyclesEquivExt : QBUCycles F ≃ₐ[K] G.extAction.upperFixed F`**, sending
   `p_lam ↦ [p_lam]` (and `G.barExt [p_lam]`) for every `lam : d.Λ`.
3. **`qbu_cycle_iff`** and **`QBUCycles_eq_iSup_even`**: For `χ ∈ Λ_K d`, the weight line
   `(Q_B^U)_χ` lies in `ker G.polyD.d` iff `χ ∈ 2P` (`∃ μ : F.P, χ = μ + μ`), and
   `Q_B^U ⊓ ker G.polyD.d = ⨆_{χ ∈ 2P} (Q_B^U)_χ`.
4. **Rank-one illustration (`degrees.tex` L372–375)**:
   - For `SL₂`, `Q_B^U ≃ₐ[K] Polynomial K` on one generator `q_α` of weight `α = 2ω`,
     and `q_α` is a cycle (`QBUCycles = QBU`).
   - For `PGL₂`, `Q_B^U ≃ₐ[K] Polynomial K` on one generator `q_α` of weight `α`,
     `q_α` is not a cycle, and `q_α ^ n` is a cycle iff `Even n`.
-/
namespace CharTwo.Highest
open AffineGroup AffineGroup.Flag AffineGroup.Flag.Data CharTwo.Lattice Symbol
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]

/-! ### 1. Equivariant weight projections, `Untwist` weights, and `Λ_K ∩ 2P = 2Λ` -/

section MonoidIntersection

variable [Algebra.FiniteType K A] {G : AffineGroup K A}

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Any `G`-equivariant algebra hom intertwines the `F.T`-weight projections `d.split`. -/
theorem split_proj_equivariant {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {F : G.Flag} (d : F.Data) {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {f : B →ₐ[K] C} (hf : X.Equivariant Y f) (χ : F.P) (x : B) :
    f ((d.split X.rep).proj χ x) = (d.split Y.rep).proj χ (f x) := by
  classical
  have hmem (μ : F.P) (y : B) (hy : y ∈ d.weight X.rep μ) : f y ∈ d.weight Y.rep μ := by
    change f y ∈ d.weights.eig Y.rep.onPoints μ
    rw [d.eig_iff Y.rep]
    intro t
    rw [Y.act_rep, hf.on_act, ← X.act_rep, (d.eig_iff X.rep).mp hy t, map_smul]
  have hsum : f x = ∑ μ ∈ (d.split X.rep).support x, f ((d.split X.rep).proj μ x) := by
    conv_lhs => rw [← (d.split X.rep).sum_proj x, map_sum]
  rw [hsum, map_sum]
  by_cases hχ : χ ∈ (d.split X.rep).support x
  · rw [Finset.sum_eq_single_of_mem χ hχ]
    · exact ((d.split Y.rep).proj_same (hmem χ _ ((d.split X.rep).weight_proj χ x))).symm
    · intro μ _ hμ
      exact (d.split Y.rep).proj_other hμ.symm (hmem μ _ ((d.split X.rep).weight_proj μ x))
  · rw [show (d.split X.rep).proj χ x = 0 from (d.split X.rep).zero_outside hχ, map_zero]
    symm
    refine Finset.sum_eq_zero fun μ hμ => ?_
    have hne : χ ≠ μ := fun h => hχ (h ▸ hμ)
    exact (d.split Y.rep).proj_other hne (hmem μ _ ((d.split X.rep).weight_proj μ x))

/-- Under `Untwist`, `U`-invariance is unchanged. -/
theorem mem_cupUntwist_upperFixed (s : G.Smooth) (F : G.Flag) (x : Untwist K G.H) :
    x ∈ (G.cupUntwist s).upperFixed F ↔ Untwist.val x ∈ G.cupAction.upperFixed F := by
  constructor
  · intro hx u hu
    have h := hx u hu
    change (G.cupAction.untwist s (G.cup_factors s)).act u x = x at h
    rw [AlgebraAction.untwist_act] at h
    exact (Untwist.of K G.H).injective (h.trans (Untwist.of_val x).symm)
  · intro hx u hu
    change (G.cupAction.untwist s (G.cup_factors s)).act u x = x
    rw [AlgebraAction.untwist_act, hx u hu, Untwist.of_val]

/-- Under `Untwist`, weight `lam` for `G.cupUntwist s` corresponds to weight `lam + lam`
for `G.cupAction`. -/
theorem mem_cupUntwist_weight (s : G.Smooth) {F : G.Flag} (d : F.Data) (lam : F.P)
    (x : Untwist K G.H) :
    x ∈ d.weight (G.cupUntwist s).rep lam ↔
      Untwist.val x ∈ d.weight G.cupAction.rep (lam + lam) := by
  change x ∈ d.weights.eig (G.cupUntwist s).rep.onPoints lam ↔
    Untwist.val x ∈ d.weights.eig G.cupAction.rep.onPoints (lam + lam)
  rw [d.eig_iff (G.cupUntwist s).rep, d.eig_iff G.cupAction.rep]
  constructor
  · intro hx t
    have h := hx t
    rw [(G.cupUntwist s).act_rep] at h
    change (G.cupAction.untwist s (G.cup_factors s)).act (F.T.τ t) x = _ at h
    rw [AlgebraAction.untwist_act] at h
    have h2 : (character lam t : K) • x =
        Untwist.of K G.H ((character (lam + lam) t : K) • Untwist.val x) := by
      conv_lhs => rw [← Untwist.of_val x]
      rw [Untwist.smul_of, sq, ← Units.val_mul, ← character_add]
    rw [h2] at h
    rw [G.cupAction.act_rep]
    exact (Untwist.of K G.H).injective h
  · intro hx t
    rw [(G.cupUntwist s).act_rep]
    change (G.cupAction.untwist s (G.cup_factors s)).act (F.T.τ t) x = _
    rw [AlgebraAction.untwist_act]
    have h := hx t
    rw [G.cupAction.act_rep] at h
    rw [h]
    conv_rhs => rw [← Untwist.of_val x]
    rw [Untwist.smul_of, sq, ← Units.val_mul, ← character_add]

variable (red : G.Reductive) (F : G.Flag) (d : F.Data)
include red

/-- Every `lam ∈ d.Λ` satisfies `lam + lam ∈ Λ_K d`. -/
theorem lam_twice_mem_Λ_K (lam : d.Λ) : lam.val + lam.val ∈ Λ_K d := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  have hexp : d.Expansion := (rank.spaces hr).lattice rank.central
  refine ⟨dominant_add lam.property.2 lam.property.2, ?_⟩
  rw [hexp.twice lam.property.1]
  exact Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (Submodule.subset_span hb)

/-- `Λ_K ∩ 2P = 2Λ`: a weight `χ ∈ Λ_K d` is divisible by `2` in `F.P` iff it is twice an
element of `d.Λ`. -/
theorem Λ_K_even_iff (χ : Λ_K d) :
    (∃ μ : F.P, χ.val = μ + μ) ↔ ∃ lam : d.Λ, χ.val = lam.val + lam.val := by
  constructor
  · rintro ⟨μ, hμ⟩
    let := red.domain
    obtain ⟨rank, hr⟩ := root_structure K G red F d
    have hexp : d.Expansion := (rank.spaces hr).lattice rank.central
    have hw0 : d.InvolutiveLongest := w0_involutive red F d
    have hχΓ : χ.val ∈ d.Γ :=
      (Submodule.span_le.mpr fun b hb => hexp.root_gamma hw0 b hb) χ.property.2
    have hμΓ : μ ∈ d.Γ := by
      apply Γ_saturated d (2 : ℤ) (by decide)
      rwa [two_zsmul, ← hμ]
    have hμdom : d.Dominant μ := by
      intro α hα
      have hnn := χ.property.1 α hα
      rw [hμ, add_pair] at hnn
      omega
    exact ⟨⟨μ, hμΓ, hμdom⟩, hμ⟩
  · rintro ⟨lam, hlam⟩
    exact ⟨lam.val, hlam⟩

/-- For every `lam : d.Λ`, the canonical generator `q_{2λ}` equals the initial form `p_λ`. -/
theorem qbuGenerator_twice_eq_initialForm (r : d.CascadeParameters) (lam : d.Λ) :
    (qbuGenerator red F d r ⟨lam.val + lam.val, lam_twice_mem_Λ_K red F d lam⟩).val =
      initialForm red F d r lam.property.2 := by
  have hstar : -d.w₀ lam.val = lam.val := ((d.mem_Γ lam.val).mp lam.property.1).symm
  have hp_wt : initialForm red F d r lam.property.2 ∈ QBUWeight F d (lam.val + lam.val) := by
    rw [mem_QBUWeight]
    refine ⟨initialForm_mem_Q_B red F d r lam.property.2,
      initialForm_upperFixed red F d r lam.property.2, fun t => ?_⟩
    have h := initialForm_torus_weight red F d r lam.property.2 t
    rwa [hstar] at h
  apply sub_eq_zero.mp
  refine qbu_unique_of_at_X red F d r
    ((QBUWeight F d (lam.val + lam.val)).sub_mem
      (qbuGenerator_weight red F d r ⟨lam.val + lam.val, lam_twice_mem_Λ_K red F d lam⟩) hp_wt) ?_
  rw [map_sub, qbuGenerator_at_X, initialForm_at_X, sub_self]

/-- Powers of `qbuGenerator` correspond to natural-number multiples in `Λ_K d`. -/
theorem qbuGenerator_pow (r : d.CascadeParameters) (χ : Λ_K d) (n : ℕ) :
    (qbuGenerator red F d r χ) ^ n = qbuGenerator red F d r (n • χ) := by
  induction n with
  | zero => rw [pow_zero, zero_smul, qbuGenerator_zero]
  | succ n ih =>
    rw [pow_succ, ih, qbuGenerator_mul, succ_nsmul]

end MonoidIntersection

/-! ### 2. The cycle subalgebra `Q_B^U ⊓ ker d_Q` and `eq:highest` -/

section HighestCycles

variable [Algebra.FiniteType K A] {G : AffineGroup K A}

/-- The subalgebra `Q_B^U ⊓ ker G.polyD.d` of `U`-fixed cycles on `V_- = g / Lie B`. -/
def QBUCycles (F : G.Flag) : Subalgebra K G.Q :=
  (QBU F) ⊓ G.polyD.cycles

omit [IsAlgClosed K] in
theorem mem_QBUCycles (F : G.Flag) (f : G.Q) :
    f ∈ QBUCycles F ↔ f ∈ QBU F ∧ G.polyD.d f = 0 := Iff.rfl

/-- Projection `Q_B^U ⊓ ker G.polyD.d →ₐ[K] H_G^U` sending a cycle `f` to its cohomology class `[f]`. -/
def qbuCyclesToH (F : G.Flag) : QBUCycles F →ₐ[K] G.cupAction.upperFixed F :=
  (G.cupClass.comp (Subalgebra.inclusion (inf_le_right : QBUCycles F ≤ G.polyD.cycles))).codRestrict
    (G.cupAction.upperFixed F) fun f u hu => by
      have h1 := AlgebraAction.Equivariant.on_act G.cup_equivariant u ⟨f.val, f.property.2⟩
      have h2 := AlgebraAction.Equivariant.on_act G.cycle_equivariant u ⟨f.val, f.property.2⟩
      have hfix : G.cycleAction.act u ⟨f.val, f.property.2⟩ = ⟨f.val, f.property.2⟩ :=
        Subtype.ext (h2.symm.trans (f.property.1.2 u hu))
      exact h1.trans (congrArg G.cupClass hfix)

omit [IsAlgClosed K] in
theorem qbuCyclesToH_apply (F : G.Flag) (f : QBUCycles F) :
    (qbuCyclesToH F f).val = G.cupClass ⟨f.val, f.property.2⟩ := rfl

/-- The `G`-equivariant algebra isomorphism `G.barExt` restricts to an isomorphism on `U`-invariants
`H_G^U ≃ₐ[K] (G.FirstExt)^U`. -/
def upperFixedBarExt (F : G.Flag) : G.cupAction.upperFixed F ≃ₐ[K] G.extAction.upperFixed F :=
  AlgEquiv.ofAlgHom
    ((G.barExt.toAlgHom.comp (G.cupAction.upperFixed F).val).codRestrict
      (G.extAction.upperFixed F) fun x u hu =>
        (AlgebraAction.Equivariant.on_act G.bar_to_ext u x.val).trans
          (congrArg G.barExt.toAlgHom (x.property u hu)))
    ((G.barExt.symm.toAlgHom.comp (G.extAction.upperFixed F).val).codRestrict
      (G.cupAction.upperFixed F) fun y u hu =>
        (AlgebraAction.Equivariant.on_act G.ext_to_bar u y.val).trans
          (congrArg G.barExt.symm.toAlgHom (y.property u hu)))
    (AlgHom.ext fun y => Subtype.ext (G.barExt.apply_symm_apply y.val))
    (AlgHom.ext fun x => Subtype.ext (G.barExt.symm_apply_apply x.val))

omit [IsAlgClosed K] in
theorem upperFixedBarExt_apply (F : G.Flag) (x : G.cupAction.upperFixed F) :
    (upperFixedBarExt F x).val = G.barExt x.val := rfl

variable (red : G.Reductive) (F : G.Flag) (d : F.Data)
include red

/-- `r.X` lies in the restricted nullcone (`G.rsq r.X = 0`). -/
theorem cascade_X_rsq (r : d.CascadeParameters) : G.rsq r.X = 0 := by
  let := red.domain
  obtain ⟨p, hs, he⟩ := r.extend red
  let strong := hs.support.strong p
  obtain ⟨_, _, hX_eq⟩ := r.realizes he
  have h1 := (p.curve strong).tangent_rsq
  rwa [hX_eq strong] at h1

/-- Projection `Q_B^U ⊓ ker d_Q → H_G^U` is injective: any coboundary vanishes at `r.X` in
every weight. -/
theorem qbuCyclesToH_injective (r : d.CascadeParameters) :
    Function.Injective (qbuCyclesToH F) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hrX : G.rsq r.X = 0 := cascade_X_rsq red F d r
  apply Subtype.ext
  apply (d.split G.adjoint.rep).zero_of_proj
  intro χ
  let z : G.polyD.cycles := ⟨f.val, f.property.2⟩
  let z_χ : G.polyD.cycles := (d.split G.cycleAction.rep).proj χ z
  have hz_val : z_χ.val = (d.split G.adjoint.rep).proj χ f.val :=
    split_proj_equivariant d G.cycle_equivariant χ z
  have hcls0 : G.cupClass z_χ = 0 := by
    rw [split_proj_equivariant d G.cup_equivariant χ z]
    have hfz : G.cupClass z = 0 := congrArg Subtype.val hf
    rw [hfz, map_zero]
  have hatX0 : G.model.atVector r.X ((d.split G.adjoint.rep).proj χ f.val) = 0 := by
    rw [← hz_val, ← coneEval_poly r.X hrX z_χ.val, ← G.evalH_cupClass z_χ, hcls0, map_zero,
      map_zero]
  have hwt : (d.split G.adjoint.rep).proj χ f.val ∈ QBUWeight F d χ :=
    ⟨QBU_proj_mem F d f.property.1 χ, (d.split G.adjoint.rep).weight_proj χ f.val⟩
  exact qbu_unique_of_at_X red F d r hwt hatX0

/-- Projection `Q_B^U ⊓ ker d_Q → H_G^U` is surjective: the classes `[p_λ]` (`λ ∈ d.Λ`) span
all of `H_G^U` via Theorem B and `Untwist`. -/
theorem qbuCyclesToH_surjective (r : d.CascadeParameters) :
    Function.Surjective (qbuCyclesToH F) := by
  classical
  have hrX : G.rsq r.X = 0 := cascade_X_rsq red F d r
  obtain ⟨e⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.upper
  -- For each `lam : d.Λ`, construct `p_lam ∈ QBUCycles F` whose class spans the `lam`-line of `Untwist`.
  let pElem (lam : d.Λ) : QBUCycles F :=
    ⟨initialForm red F d r lam.property.2,
      ⟨initialForm_mem_Q_B red F d r lam.property.2,
        initialForm_upperFixed red F d r lam.property.2⟩,
      initialForm_cycle_of_Γ red F d r lam.property.1 lam.property.2⟩
  have hpElem_wt (lam : d.Λ) :
      (qbuCyclesToH F (pElem lam)).val ∈ d.weight G.cupAction.rep (lam.val + lam.val) := by
    have hstar : -d.w₀ lam.val = lam.val := ((d.mem_Γ lam.val).mp lam.property.1).symm
    change G.cupClass ⟨(pElem lam).val, (pElem lam).property.2⟩ ∈
      d.weights.eig G.cupAction.rep.onPoints (lam.val + lam.val)
    rw [d.eig_iff G.cupAction.rep]
    intro t
    rw [G.cupAction.act_rep, AlgebraAction.Equivariant.on_act G.cup_equivariant]
    have hcyc : G.cycleAction.act (F.T.τ t) ⟨(pElem lam).val, (pElem lam).property.2⟩ =
        (character (lam.val + lam.val) t : K) • ⟨(pElem lam).val, (pElem lam).property.2⟩ := by
      apply Subtype.ext
      have h1 := AlgebraAction.Equivariant.on_act G.cycle_equivariant (F.T.τ t)
        ⟨(pElem lam).val, (pElem lam).property.2⟩
      have h2 := initialForm_torus_weight red F d r lam.property.2 t
      rw [hstar] at h2
      exact h1.symm.trans h2
    rw [hcyc, map_smul]
  let uyElem (lam : d.Λ) : (G.cupUntwist red.smooth).upperFixed F :=
    ⟨Untwist.of K G.H (qbuCyclesToH F (pElem lam)).val,
      (mem_cupUntwist_upperFixed red.smooth F _).mpr (qbuCyclesToH F (pElem lam)).property⟩
  have huy_ne (lam : d.Λ) : uyElem lam ≠ 0 := by
    intro h0
    have hval0 : G.cupClass ⟨(pElem lam).val, (pElem lam).property.2⟩ = 0 :=
      (Untwist.of K G.H).injective ((congrArg Subtype.val h0).trans (map_zero _).symm)
    have h1 := initialForm_at_X red F d r lam.property.2
    rw [← coneEval_poly r.X hrX, ← G.evalH_cupClass ⟨(pElem lam).val, (pElem lam).property.2⟩,
      hval0, map_zero, map_zero] at h1
    exact zero_ne_one h1
  have huy_single (lam : d.Λ) :
      e.equiv (uyElem lam) = AddMonoidAlgebra.single lam ((e.equiv (uyElem lam)).coeff lam) := by
    have hwt : (uyElem lam).val ∈ d.weight (G.cupUntwist red.smooth).rep lam.val :=
      (mem_cupUntwist_weight red.smooth d lam.val _).mpr (hpElem_wt lam)
    have hzero := (e.weight lam.val (uyElem lam)).mp hwt
    apply AddMonoidAlgebra.ext
    ext μ
    rw [AddMonoidAlgebra.coeff_single]
    by_cases hμ : μ = lam
    · subst hμ; rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hμ]
      exact hzero μ (fun h => hμ (Subtype.ext h))
  have hc_ne (lam : d.Λ) : (e.equiv (uyElem lam)).coeff lam ≠ 0 := by
    intro hc0
    have h0 : e.equiv (uyElem lam) = 0 := by
      rw [huy_single lam, hc0, AddMonoidAlgebra.single_zero]
    exact huy_ne lam (e.equiv.injective (h0.trans (map_zero _).symm))
  -- Now express any `y : G.cupAction.upperFixed F` in terms of `pElem lam`.
  intro y
  let uy : (G.cupUntwist red.smooth).upperFixed F :=
    ⟨Untwist.of K G.H y.val, (mem_cupUntwist_upperFixed red.smooth F _).mpr y.property⟩
  let a : AddMonoidAlgebra K d.Λ := e.equiv uy
  let coeff_scale (lam : d.Λ) : K := a.coeff lam * ((e.equiv (uyElem lam)).coeff lam)⁻¹
  have huy_eq : uy = ∑ lam ∈ a.coeff.support, coeff_scale lam • uyElem lam := by
    apply e.equiv.injective
    rw [map_sum]
    conv_lhs => rw [show e.equiv uy = a from rfl, a.sum_coeff_single.symm]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [map_smul, huy_single lam, AddMonoidAlgebra.smul_single, smul_eq_mul,
      show coeff_scale lam * (e.equiv (uyElem lam)).coeff lam = a.coeff lam by
        dsimp only [coeff_scale]
        rw [mul_assoc, inv_mul_cancel₀ (hc_ne lam), mul_one]]
  refine ⟨∑ lam ∈ a.coeff.support, (coeff_scale lam ^ 2) • pElem lam, ?_⟩
  apply Subtype.ext
  have hval := congrArg (fun z : (G.cupUntwist red.smooth).upperFixed F => Untwist.val z.val) huy_eq
  change y.val = Untwist.val ((∑ lam ∈ a.coeff.support, coeff_scale lam • uyElem lam).val) at hval
  have hcoe_sum : (∑ lam ∈ a.coeff.support, coeff_scale lam • uyElem lam).val =
      ∑ lam ∈ a.coeff.support, coeff_scale lam • (uyElem lam).val := by
    change ((G.cupUntwist red.smooth).upperFixed F).val _ = _
    rw [map_sum]; rfl
  rw [hcoe_sum] at hval
  have hval_sum : Untwist.val (∑ lam ∈ a.coeff.support, coeff_scale lam • (uyElem lam).val) =
      ∑ lam ∈ a.coeff.support, (coeff_scale lam ^ 2) • (qbuCyclesToH F (pElem lam)).val := by
    change (Untwist.of K G.H).symm _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun lam _ => ?_
    change Untwist.val (coeff_scale lam • (uyElem lam).val) = _
    rw [Untwist.val_smul]
    rfl
  rw [hval_sum] at hval
  rw [hval, map_sum]
  change (G.cupAction.upperFixed F).val _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [map_smul]; rfl

/-- **Proposition 10.7 (`eq:highest`) for bar cohomology `H_G`**:
Projection to cohomology induces a `K`-algebra isomorphism
`(Q_B^U ⊓ ker G.polyD.d) ≃ₐ[K] H_G^U`. -/
def highestCyclesEquivH (r : d.CascadeParameters) :
    QBUCycles F ≃ₐ[K] G.cupAction.upperFixed F :=
  AlgEquiv.ofBijective (qbuCyclesToH F)
    ⟨qbuCyclesToH_injective red F d r, qbuCyclesToH_surjective red F d r⟩

/-- **Proposition 10.7 (`eq:highest`) for `FirstExt`**:
Projection to cohomology composed with `G.barExt` induces a `K`-algebra isomorphism
`(Q_B^U ⊓ ker G.polyD.d) ≃ₐ[K] (G.FirstExt)^U`. -/
def highestCyclesEquivExt (r : d.CascadeParameters) :
    QBUCycles F ≃ₐ[K] G.extAction.upperFixed F :=
  (highestCyclesEquivH red F d r).trans (upperFixedBarExt F)

/-- `highestCyclesEquivH` sends every `p_λ` (`λ ∈ d.Λ`) to its cohomology class `[p_λ]`. -/
theorem highestCyclesEquivH_initialForm (r : d.CascadeParameters) (lam : d.Λ) :
    (highestCyclesEquivH red F d r
      ⟨initialForm red F d r lam.property.2,
        ⟨initialForm_mem_Q_B red F d r lam.property.2,
          initialForm_upperFixed red F d r lam.property.2⟩,
        initialForm_cycle_of_Γ red F d r lam.property.1 lam.property.2⟩).val =
      G.cupClass ⟨initialForm red F d r lam.property.2,
        initialForm_cycle_of_Γ red F d r lam.property.1 lam.property.2⟩ := rfl

/-- `highestCyclesEquivExt` sends every `p_λ` (`λ ∈ d.Λ`) to `G.barExt [p_λ]`. -/
theorem highestCyclesEquivExt_initialForm (r : d.CascadeParameters) (lam : d.Λ) :
    (highestCyclesEquivExt red F d r
      ⟨initialForm red F d r lam.property.2,
        ⟨initialForm_mem_Q_B red F d r lam.property.2,
          initialForm_upperFixed red F d r lam.property.2⟩,
        initialForm_cycle_of_Γ red F d r lam.property.1 lam.property.2⟩).val =
      G.barExt (G.cupClass ⟨initialForm red F d r lam.property.2,
        initialForm_cycle_of_Γ red F d r lam.property.1 lam.property.2⟩) := rfl

/-! ### 3. The cycle criterion: `(Q_B^U)_χ ⊆ ker d_Q ↔ χ ∈ 2P` -/

/-- **Cycle criterion on generators**: for `χ ∈ Λ_K d`, `q_χ` is a cycle iff `χ ∈ 2P`. -/
theorem qbuGenerator_cycle_iff (r : d.CascadeParameters) (χ : Λ_K d) :
    G.polyD.d (qbuGenerator red F d r χ).val = 0 ↔ ∃ μ : F.P, χ.val = μ + μ := by
  classical
  constructor
  · intro hcyc
    obtain ⟨e⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.upper
    let f : QBUCycles F := ⟨(qbuGenerator red F d r χ).val, (qbuGenerator red F d r χ).property, hcyc⟩
    let y : G.cupAction.upperFixed F := qbuCyclesToH F f
    have hy_ne : y.val ≠ 0 := by
      intro h0
      have hf0 : f = 0 := qbuCyclesToH_injective red F d r (Subtype.ext (by rw [map_zero]; exact h0))
      exact qbuGenerator_ne_zero red F d r χ (congrArg Subtype.val hf0)
    have hy_wt : y.val ∈ d.weight G.cupAction.rep χ.val := by
      change G.cupClass ⟨f.val, f.property.2⟩ ∈ d.weights.eig G.cupAction.rep.onPoints χ.val
      rw [d.eig_iff G.cupAction.rep]
      intro t
      rw [G.cupAction.act_rep, AlgebraAction.Equivariant.on_act G.cup_equivariant]
      have hcyc_t : G.cycleAction.act (F.T.τ t) ⟨f.val, f.property.2⟩ =
          (character χ.val t : K) • ⟨f.val, f.property.2⟩ := by
        apply Subtype.ext
        have h1 := AlgebraAction.Equivariant.on_act G.cycle_equivariant (F.T.τ t) ⟨f.val, f.property.2⟩
        exact h1.symm.trans (((mem_QBUWeight F d χ.val _).mp (qbuGenerator_weight red F d r χ)).2.2 t)
      rw [hcyc_t, map_smul]
    let uy : (G.cupUntwist red.smooth).upperFixed F :=
      ⟨Untwist.of K G.H y.val, (mem_cupUntwist_upperFixed red.smooth F _).mpr y.property⟩
    let a : AddMonoidAlgebra K d.Λ := e.equiv uy
    let zLam (lam : d.Λ) : (G.cupUntwist red.smooth).upperFixed F :=
      e.equiv.symm (AddMonoidAlgebra.single lam 1)
    have huy_eq : uy = ∑ lam ∈ a.coeff.support, a.coeff lam • zLam lam := by
      apply e.equiv.injective
      rw [map_sum]
      conv_lhs => rw [show e.equiv uy = a from rfl, a.sum_coeff_single.symm]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [map_smul, show e.equiv (zLam lam) = AddMonoidAlgebra.single lam 1 from
        e.equiv.apply_symm_apply _, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have hy_sum : y.val = ∑ lam ∈ a.coeff.support,
        (a.coeff lam ^ 2) • Untwist.val (zLam lam).val := by
      have hval := congrArg (fun z : (G.cupUntwist red.smooth).upperFixed F => Untwist.val z.val) huy_eq
      change y.val = Untwist.val ((∑ lam ∈ a.coeff.support, a.coeff lam • zLam lam).val) at hval
      have hcoe : (∑ lam ∈ a.coeff.support, a.coeff lam • zLam lam).val =
          ∑ lam ∈ a.coeff.support, a.coeff lam • (zLam lam).val := by
        change ((G.cupUntwist red.smooth).upperFixed F).val _ = _
        rw [map_sum]; rfl
      rw [hcoe] at hval
      rw [hval]
      change (Untwist.of K G.H).symm _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun lam _ => ?_
      change Untwist.val (a.coeff lam • (zLam lam).val) = _
      rw [Untwist.val_smul]
    have hz_wt (lam : d.Λ) :
        Untwist.val (zLam lam).val ∈ d.weight G.cupAction.rep (lam.val + lam.val) := by
      rw [← mem_cupUntwist_weight red.smooth d lam.val (zLam lam).val, e.weight]
      intro μ hμ
      rw [show e.equiv (zLam lam) = AddMonoidAlgebra.single lam 1 from e.equiv.apply_symm_apply _,
        AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (fun h => hμ (congrArg Subtype.val h))]
    have hproj := congrArg ((d.split G.cupAction.rep).proj χ.val) hy_sum
    rw [(d.split G.cupAction.rep).proj_same hy_wt, map_sum] at hproj
    by_contra hno
    apply hy_ne
    rw [hproj]
    refine Finset.sum_eq_zero fun lam _ => ?_
    have hne : χ.val ≠ lam.val + lam.val := fun h => hno ⟨lam.val, h⟩
    rw [map_smul, (d.split G.cupAction.rep).proj_other hne (hz_wt lam), smul_zero]
  · intro hev
    obtain ⟨lam, hlam⟩ := (Λ_K_even_iff red F d χ).mp hev
    have hχ_eq : χ = ⟨lam.val + lam.val, lam_twice_mem_Λ_K red F d lam⟩ := Subtype.ext hlam
    rw [hχ_eq, qbuGenerator_twice_eq_initialForm red F d r lam]
    exact initialForm_cycle_of_Γ red F d r lam.property.1 lam.property.2

/-- **Cycle criterion on weight lines (Proposition 10.7)**:
for `χ ∈ Λ_K d`, `(Q_B^U)_χ ⊆ ker G.polyD.d` iff `χ ∈ 2P`. -/
theorem qbu_cycle_iff (r : d.CascadeParameters) (χ : Λ_K d) :
    QBUWeight F d χ.val ≤ LinearMap.ker G.polyD.d.toLinearMap ↔
      ∃ μ : F.P, χ.val = μ + μ := by
  rw [← qbuGenerator_cycle_iff red F d r χ]
  constructor
  · intro hle
    exact hle (qbuGenerator_weight red F d r χ)
  · intro hcyc f hf
    rw [qbu_eq_smul_generator red F d r χ hf]
    change G.polyD.d.toLinearMap (_ • (qbuGenerator red F d r χ).val) = 0
    rw [map_smul, show G.polyD.d.toLinearMap (qbuGenerator red F d r χ).val = 0 from hcyc,
      smul_zero]

/-- **Left-hand equality of `eq:highest`**:
`Q_B^U ⊓ ker d_Q = ⨆_{χ ∈ 2P} (Q_B^U)_χ = ⨆_{λ ∈ Λ} (Q_B^U)_{2λ}`. -/
theorem QBUCycles_eq_iSup_even (r : d.CascadeParameters) :
    (QBUCycles F).toSubmodule =
      ⨆ (χ : Λ_K d) (_ : ∃ μ : F.P, χ.val = μ + μ), QBUWeight F d χ.val := by
  classical
  apply le_antisymm
  · intro f hf
    have hsum : f = ∑ χ ∈ (d.split G.adjoint.rep).support f, (d.split G.adjoint.rep).proj χ f :=
      ((d.split G.adjoint.rep).sum_proj f).symm
    rw [hsum]
    refine Submodule.sum_mem _ fun χ _ => ?_
    by_cases h0 : (d.split G.adjoint.rep).proj χ f = 0
    · rw [h0]; exact Submodule.zero_mem _
    · have hwt : (d.split G.adjoint.rep).proj χ f ∈ QBUWeight F d χ :=
        ⟨QBU_proj_mem F d hf.1 χ, (d.split G.adjoint.rep).weight_proj χ f⟩
      let := red.domain
      obtain ⟨p, hs, he⟩ := r.extend red
      have hχΛ : χ ∈ Λ_K d := (qbu_weight_structure red F d r hs he hwt h0).1
      have hcyc_proj : G.polyD.d ((d.split G.adjoint.rep).proj χ f) = 0 := by
        let z : G.polyD.cycles := ⟨f, hf.2⟩
        have hval : ((d.split G.cycleAction.rep).proj χ z).val =
            (d.split G.adjoint.rep).proj χ f :=
          split_proj_equivariant d G.cycle_equivariant χ z
        rw [← hval]
        exact ((d.split G.cycleAction.rep).proj χ z).property
      have hev : ∃ μ : F.P, χ = μ + μ := by
        have hsmul := qbu_eq_smul_generator red F d r ⟨χ, hχΛ⟩ hwt
        have hatX_ne : G.model.atVector r.X ((d.split G.adjoint.rep).proj χ f) ≠ 0 :=
          fun hz => h0 (qbu_unique_of_at_X red F d r hwt hz)
        rw [hsmul] at hcyc_proj
        change G.polyD.d.toLinearMap (_ • (qbuGenerator red F d r ⟨χ, hχΛ⟩).val) = 0 at hcyc_proj
        rw [map_smul] at hcyc_proj
        have hqcyc : G.polyD.d (qbuGenerator red F d r ⟨χ, hχΛ⟩).val = 0 :=
          (smul_eq_zero.mp hcyc_proj).resolve_left hatX_ne
        exact (qbuGenerator_cycle_iff red F d r ⟨χ, hχΛ⟩).mp hqcyc
      refine Submodule.mem_iSup_of_mem ⟨χ, hχΛ⟩ ?_
      refine Submodule.mem_iSup_of_mem hev ?_
      exact hwt
  · refine iSup_le fun χ => iSup_le fun hev => ?_
    intro f hf
    refine ⟨hf.1, ?_⟩
    exact (qbu_cycle_iff red F d r χ).mpr hev hf

end HighestCycles

/-! ### 4. Rank-one illustration: `SL₂` vs `PGL₂` (`degrees.tex` L372–375) -/

section RankOneExamples

/-- Helper: if `Λ_K d` is freely generated by a single nonzero weight `α₀`, then `Q_B^U` is
isomorphic as a `K`-algebra to `Polynomial K`, sending `q_{α₀}` to `Polynomial.X`. -/
private def qbuPolyEquivOfRankOne [Algebra.FiniteType K A] {G : AffineGroup K A}
    (red : G.Reductive) (F : G.Flag) (d : F.Data) (r : d.CascadeParameters)
    (α₀ : Λ_K d) (hgen : ∀ χ : Λ_K d, ∃ n : ℕ, χ = n • α₀)
    (hinj : ∀ m n : ℕ, m • α₀ = n • α₀ → m = n) :
    QBU F ≃ₐ[K] Polynomial K := by
  let idx (χ : Λ_K d) : ℕ := (hgen χ).choose
  have hidx_spec (χ : Λ_K d) : χ = idx χ • α₀ := (hgen χ).choose_spec
  have hidx_nsmul (n : ℕ) : idx (n • α₀) = n := hinj _ _ (hidx_spec (n • α₀)).symm
  have hidx_zero : idx 0 = 0 := by simpa [zero_smul] using hidx_nsmul 0
  have hidx_add (χ ψ : Λ_K d) : idx (χ + ψ) = idx χ + idx ψ := by
    apply hinj
    rw [add_nsmul, ← hidx_spec χ, ← hidx_spec ψ, ← hidx_spec (χ + ψ)]
  let toPoly : QBU F →ₐ[K] Polynomial K :=
    (AddMonoidAlgebra.lift K (Polynomial K) (Λ_K d)
      { toFun := fun χ => (Polynomial.X : Polynomial K) ^ idx χ.toAdd
        map_one' := by change Polynomial.X ^ idx 0 = 1; rw [hidx_zero, pow_zero]
        map_mul' := fun χ ψ => by
          change Polynomial.X ^ idx (χ.toAdd + ψ.toAdd) =
            Polynomial.X ^ idx χ.toAdd * Polynomial.X ^ idx ψ.toAdd
          rw [hidx_add, pow_add] }).comp (qbuEquiv red F d r).toAlgHom
  let fromPoly : Polynomial K →ₐ[K] QBU F := Polynomial.aeval (qbuGenerator red F d r α₀)
  refine AlgEquiv.ofAlgHom toPoly fromPoly ?_ ?_
  · apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply, fromPoly, Polynomial.aeval_X, toPoly,
      AlgEquiv.coe_toAlgHom, qbuEquiv_generator]
    rw [AddMonoidAlgebra.lift_single, one_smul]
    change Polynomial.X ^ idx α₀ = Polynomial.X
    rw [show idx α₀ = 1 by simpa [one_nsmul] using hidx_nsmul 1, pow_one]
  · apply AlgHom.ext
    intro f
    let a := qbuEquiv red F d r f
    have hfa : f = (qbuEquiv red F d r).symm a := ((qbuEquiv red F d r).symm_apply_apply f).symm
    rw [hfa, AlgHom.comp_apply, AlgHom.id_apply]
    have hsum : a = ∑ χ ∈ a.coeff.support, AddMonoidAlgebra.single χ (a.coeff χ) :=
      a.sum_coeff_single.symm
    conv_lhs => rw [hsum]
    conv_rhs => rw [hsum]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [qbuEquiv_symm_single]
    simp only [toPoly, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_smul, qbuEquiv_generator]
    rw [AddMonoidAlgebra.lift_single, one_smul]
    change a.coeff χ • Polynomial.aeval (qbuGenerator red F d r α₀)
        ((Polynomial.X : Polynomial K) ^ idx χ) = _
    rw [map_pow, Polynomial.aeval_X, qbuGenerator_pow, ← hidx_spec χ]

private theorem qbuPolyEquivOfRankOne_generator [Algebra.FiniteType K A] {G : AffineGroup K A}
    (red : G.Reductive) (F : G.Flag) (d : F.Data) (r : d.CascadeParameters)
    (α₀ : Λ_K d) (hgen : ∀ χ : Λ_K d, ∃ n : ℕ, χ = n • α₀)
    (hinj : ∀ m n : ℕ, m • α₀ = n • α₀ → m = n) :
    qbuPolyEquivOfRankOne red F d r α₀ hgen hinj (qbuGenerator red F d r α₀) = Polynomial.X := by
  unfold qbuPolyEquivOfRankOne
  change (AddMonoidAlgebra.lift K (Polynomial K) (Λ_K d) _)
      (qbuEquiv red F d r (qbuGenerator red F d r α₀)) = Polynomial.X
  rw [qbuEquiv_generator, AddMonoidAlgebra.lift_single, one_smul]
  change Polynomial.X ^ (hgen α₀).choose = Polynomial.X
  have h1 : (hgen α₀).choose = 1 :=
    hinj _ _ ((hgen α₀).choose_spec.symm.trans (one_nsmul α₀).symm)
  rw [h1, pow_one]

/-- **Rank-one illustration for `SL₂` (`degrees.tex` L372–374)**:
For every flag `F`, data `d`, and cascade choice `r` on `SL₂`:
the positive root `α = 2ω` lies in `Λ_K d`, `Q_B^U ≃ₐ[K] Polynomial K` is generated by the
single weight-`α` generator `q_α`, and `q_α` IS a cycle (so `QBUCycles F = QBU F`). -/
theorem sl2_qbu_rank_one (F : (SL2.group K).Flag) (d : F.Data) (r : d.CascadeParameters) :
    let α : F.P := SL2.ω d + SL2.ω d
    ∃ (hα : α ∈ Λ_K d),
      let q_α := qbuGenerator (SL2.reductive K) F d r ⟨α, hα⟩
      (∃ e : QBU F ≃ₐ[K] Polynomial K, e q_α = Polynomial.X) ∧
        (SL2.group K).polyD.d q_α.val = 0 ∧
        QBUCycles F = QBU F := by
  let α : F.P := SL2.ω d + SL2.ω d
  have hcas : d.cascade = {α} := (SL2.cascade_all d).trans (SL2.roots d)
  have hα_deg : d.degree α = 2 := by
    rw [d.degree_add, SL2.degree_ω]; norm_num
  have hdeg_zsmul (m : ℤ) (x : F.P) : d.degree (m • x) = m * d.degree x := smul_pair m x d.η
  have hα_mem : α ∈ Λ_K d := by
    refine ⟨fun β hβ => ?_, Submodule.subset_span (by rw [hcas]; exact Finset.mem_singleton_self _)⟩
    rw [SL2.roots d, Finset.mem_singleton] at hβ
    subst hβ
    rw [← SL2.η d]
    change 0 ≤ d.degree α
    omega
  let α₀ : Λ_K d := ⟨α, hα_mem⟩
  have hgen : ∀ χ : Λ_K d, ∃ n : ℕ, χ = n • α₀ := by
    intro χ
    have hspan : χ.val ∈ Submodule.span ℤ ({α} : Set F.P) := by
      simpa [hcas] using χ.property.2
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.mp hspan
    have hdom : 0 ≤ d.degree χ.val := by
      change 0 ≤ Lattice.pair χ.val d.η
      rw [SL2.η d]
      exact χ.property.1 α (by rw [SL2.roots d]; exact Finset.mem_singleton_self _)
    have hdeg_m : d.degree χ.val = 2 * m := by
      rw [← hm, hdeg_zsmul, hα_deg]; ring
    have hm_nn : 0 ≤ m := by omega
    refine ⟨m.toNat, Subtype.ext ?_⟩
    change χ.val = m.toNat • α
    rw [← Nat.cast_smul_eq_nsmul ℤ, Int.toNat_of_nonneg hm_nn, hm]
  have hinj : ∀ m n : ℕ, m • α₀ = n • α₀ → m = n := by
    intro m n h
    have hval : m • α = n • α := congrArg Subtype.val h
    have hdeg := congrArg d.degree hval
    rw [← Nat.cast_smul_eq_nsmul ℤ, ← Nat.cast_smul_eq_nsmul ℤ,
      hdeg_zsmul, hdeg_zsmul, hα_deg] at hdeg
    omega
  refine ⟨hα_mem,
    ⟨qbuPolyEquivOfRankOne (SL2.reductive K) F d r α₀ hgen hinj,
      qbuPolyEquivOfRankOne_generator (SL2.reductive K) F d r α₀ hgen hinj⟩, ?_, ?_⟩
  · exact (qbuGenerator_cycle_iff (SL2.reductive K) F d r α₀).mpr ⟨SL2.ω d, rfl⟩
  · apply le_antisymm inf_le_left
    intro f hf
    refine ⟨hf, ?_⟩
    change (SL2.group K).polyD.d f = 0
    let a := qbuEquiv (SL2.reductive K) F d r ⟨f, hf⟩
    have heq : f = ((qbuEquiv (SL2.reductive K) F d r).symm a).val :=
      congrArg Subtype.val ((qbuEquiv (SL2.reductive K) F d r).symm_apply_apply ⟨f, hf⟩).symm
    have hsum : a = ∑ χ ∈ a.coeff.support, AddMonoidAlgebra.single χ (a.coeff χ) :=
      a.sum_coeff_single.symm
    rw [heq, hsum, map_sum]
    have hcoe : (∑ χ ∈ a.coeff.support,
        (qbuEquiv (SL2.reductive K) F d r).symm (AddMonoidAlgebra.single χ (a.coeff χ))).val =
        ∑ χ ∈ a.coeff.support,
          a.coeff χ • (qbuGenerator (SL2.reductive K) F d r χ).val := by
      change (QBU F).val _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [qbuEquiv_symm_single]; rfl
    rw [hcoe]
    change (SL2.group K).polyD.d.toLinearMap _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun χ _ => ?_
    obtain ⟨n, rfl⟩ := hgen χ
    rw [map_smul]
    have hcyc : (SL2.group K).polyD.d (qbuGenerator (SL2.reductive K) F d r (n • α₀)).val = 0 := by
      rw [qbuGenerator_cycle_iff (SL2.reductive K) F d r (n • α₀)]
      exact ⟨n • SL2.ω d, by change n • (SL2.ω d + SL2.ω d) = _; rw [smul_add]⟩
    rw [show (SL2.group K).polyD.d.toLinearMap _ = 0 from hcyc, smul_zero]

attribute [local instance] PGL2.finite_type

/-- **Rank-one illustration for `PGL₂` (`degrees.tex` L372–375)**:
For every flag `F`, data `d`, and cascade choice `r` on `PGL₂`:
the primitive positive root `α = PGL2.α d` lies in `Λ_K d`, `Q_B^U ≃ₐ[K] Polynomial K` is
generated by the single weight-`α` generator `q_α`, `q_α` is NOT a cycle, and for every `n : ℕ`,
`(q_α ^ n).val` is a cycle iff `Even n`. -/
theorem pgl2_qbu_rank_one (F : (PGL2.group K).Flag) (d : F.Data) (r : d.CascadeParameters) :
    let α : F.P := PGL2.α d
    ∃ (hα : α ∈ Λ_K d),
      let q_α := qbuGenerator (PGL2.reductive K) F d r ⟨α, hα⟩
      (∃ e : QBU F ≃ₐ[K] Polynomial K, e q_α = Polynomial.X) ∧
        (PGL2.group K).polyD.d q_α.val ≠ 0 ∧
        ∀ n : ℕ, (PGL2.group K).polyD.d (q_α ^ n).val = 0 ↔ Even n := by
  let α : F.P := PGL2.α d
  have hcas : d.cascade = {α} := (PGL2.cascade_all d).trans (PGL2.roots d)
  have hα_deg : d.degree α = 2 := PGL2.degree_α d
  have hdeg_zsmul (m : ℤ) (x : F.P) : d.degree (m • x) = m * d.degree x := smul_pair m x d.η
  have hα_mem : α ∈ Λ_K d :=
    ⟨(PGL2.α_mem d).2, Submodule.subset_span (by rw [hcas]; exact Finset.mem_singleton_self _)⟩
  let α₀ : Λ_K d := ⟨α, hα_mem⟩
  have hgen : ∀ χ : Λ_K d, ∃ n : ℕ, χ = n • α₀ := by
    intro χ
    have hspan : χ.val ∈ Submodule.span ℤ ({α} : Set F.P) := by
      simpa [hcas] using χ.property.2
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.mp hspan
    have hdom : 0 ≤ d.degree χ.val := by
      change 0 ≤ Lattice.pair χ.val d.η
      rw [PGL2.η d]
      exact χ.property.1 α (by rw [PGL2.roots d]; exact Finset.mem_singleton_self _)
    have hdeg_m : d.degree χ.val = 2 * m := by
      rw [← hm, hdeg_zsmul, hα_deg]; ring
    have hm_nn : 0 ≤ m := by omega
    refine ⟨m.toNat, Subtype.ext ?_⟩
    change χ.val = m.toNat • α
    rw [← Nat.cast_smul_eq_nsmul ℤ, Int.toNat_of_nonneg hm_nn, hm]
  have hinj : ∀ m n : ℕ, m • α₀ = n • α₀ → m = n := by
    intro m n h
    have hval : m • α = n • α := congrArg Subtype.val h
    have hdeg := congrArg d.degree hval
    rw [← Nat.cast_smul_eq_nsmul ℤ, ← Nat.cast_smul_eq_nsmul ℤ,
      hdeg_zsmul, hdeg_zsmul, hα_deg] at hdeg
    omega
  have hpow_cyc (n : ℕ) :
      (PGL2.group K).polyD.d ((qbuGenerator (PGL2.reductive K) F d r α₀) ^ n).val = 0 ↔
        Even n := by
    rw [qbuGenerator_pow (PGL2.reductive K) F d r α₀ n,
      qbuGenerator_cycle_iff (PGL2.reductive K) F d r (n • α₀)]
    constructor
    · rintro ⟨μ, hμ⟩
      obtain ⟨m, rfl⟩ := PGL2.primitive d μ
      have hdeg := congrArg d.degree hμ
      change d.degree (n • α) = d.degree (m • α + m • α) at hdeg
      rw [← Nat.cast_smul_eq_nsmul ℤ, d.degree_add, hdeg_zsmul, hdeg_zsmul, hα_deg] at hdeg
      have hm_nn : 0 ≤ m := by omega
      exact ⟨m.toNat, by omega⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k • α, by change (k + k) • α = _; rw [add_nsmul]⟩
  refine ⟨hα_mem,
    ⟨qbuPolyEquivOfRankOne (PGL2.reductive K) F d r α₀ hgen hinj,
      qbuPolyEquivOfRankOne_generator (PGL2.reductive K) F d r α₀ hgen hinj⟩, ?_, hpow_cyc⟩
  intro hcyc
  have h1 : Even (1 : ℕ) := (hpow_cyc 1).mp (by simpa [pow_one] using hcyc)
  exact Nat.not_even_one h1

end RankOneExamples

end
end CharTwo.Highest
