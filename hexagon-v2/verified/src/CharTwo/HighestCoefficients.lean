import CharTwo.HighestStabilizers
import CharTwo.MinorExistence
import CharTwo.SymbolCentralHeight
import CharTwo.SymbolBorelDensity
import CharTwo.SymbolVelocity
import CharTwo.AdicAction

/-!
# Extremal matrix coefficients and exact ordinary order (Proposition 10.7, part 1)

For every connected reductive group `G` over an algebraically closed field `K` of
characteristic two, every flag `F : G.Flag`, every `d : F.Data`, every compatible
cascade choice `r : d.CascadeParameters`, and every dominant weight `lam : F.P`
(`d.Dominant lam`):

1. **`all_dominant_realized`**: Every dominant weight `lam` admits a unique normalized
   principal minor `x_lam` (`F.Minor lam x_lam`).
2. **`extremalCoeff`**: The normalized extremal matrix coefficient
   `a_lam := G.regularR r.n x_lam` satisfies `a_lam(r.n) = 1`, `a_lam * a_μ = a_{lam + μ}`,
   `G.σ a_lam = a_{-d.w₀ lam}`, left/right `U`-invariance, and `(r.lower t).eval a_lam = t^{d(lam)}`.
3. **`extremalCoeff_order`**: `a_lam` has exact **ordinary** order `d(lam)` at `1`:
   `a_lam ∈ G.m ^ (d.degree lam).toNat` and `a_lam ∉ G.m ^ ((d.degree lam).toNat + 1)`.
4. **`initialForm`**: Its initial form `p_lam := G.initial red.smooth a_lam _` belongs to
   `Q_B F ⊓ G.adjoint.upperFixed F`, is a `T`-eigenvector of weight `lam + (-d.w₀ lam)` and
   homogeneous of degree `(d.degree lam).toNat`, satisfies `G.model.atVector r.X p_lam = 1`,
   `p_lam * p_μ = p_{lam + μ}`, and `G.polyD.d p_lam = 0` whenever `lam ∈ d.Γ`.
-/
namespace CharTwo.Highest
open AffineGroup AffineGroup.Flag AffineGroup.Flag.Data CharTwo.Lattice Symbol Polynomial
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A]

/-! ### 1. Principal minors for all dominant weights -/

section AllDominant

variable {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- Adjoint block determinant realizing `d.determinantWeight a` for ANY dominant `a : F.P`
(not requiring `a ∈ d.Γ`). -/
private theorem dominant_determinant_realized (red : G.Reductive)
    {p : d.RootGroups} (h : p.RootSpaces) {a : F.P} (ha : d.Dominant a) :
    F.Realized (d.determinantWeight a) := by
  classical
  let sep := G.separating_of_smooth red.smooth
  let ι := ↥(d.radicalRoots a)
  let vec : ι → G.lie := fun j => (p.root j.val (d.radical_subset a j.property)).minus.vector
  have hwt (j : ι) : F.T.Weight (-j.val) (vec j) := (p.root _ _).minus.vector_weight
  have hne (j : ι) : vec j ≠ 0 := h.minus_nonzero (d.radical_subset a j.property)
  let coeff (j : ι) : G.lie →ₗ[K] K :=
    (Module.Projective.exists_dual_eq_one K (hne j)).choose.comp (d.weightProj (-j.val))
  have hcoeff_same (j : ι) : coeff j (vec j) = 1 := by
    rw [show coeff j (vec j) = _ from rfl, LinearMap.comp_apply, d.weightProj_same (hwt j)]
    exact (Module.Projective.exists_dual_eq_one K (hne j)).choose_spec
  have hcoeff_ne (j : ι) {b : F.P} {x : G.lie} (hb : -j.val ≠ b) (hx : F.T.Weight b x) :
      coeff j x = 0 := by
    rw [show coeff j x = _ from rfl, LinearMap.comp_apply, d.weightProj_other hb hx, map_zero]
  have hdelta (j k : ι) : coeff j (vec k) = if j = k then 1 else 0 := by
    split_ifs with he
    · subst he; exact hcoeff_same j
    · exact hcoeff_ne j (fun h' => he (Subtype.ext (neg_injective h'))) (hwt k)
  let proj : G.lie →ₗ[K] G.lie := ∑ j : ι, (coeff j).smulRight (vec j)
  have hproj_apply (x : G.lie) : proj x = ∑ j : ι, coeff j x • vec j := by
    simp only [proj, LinearMap.sum_apply, LinearMap.smulRight_apply]
  have hproj_vec (j : ι) : proj (vec j) = vec j := by simp [hproj_apply, hdelta]
  have hproj_neg {b : F.P} {x : G.lie} (hx : F.T.Weight b x) (hb : d.metric b a < 0) :
      proj x = x := by
    by_cases hz : x = 0
    · rw [hz, map_zero]
    have hbn : b ≠ 0 := fun he => by rw [he, d.metric_zero] at hb; exact lt_irrefl _ hb
    have hr := (h.support _ hbn _ hz hx).resolve_left
      (fun hm => (not_lt_of_ge (d.metric_of_dominant ha hm)) hb)
    have ht : -b ∈ d.radicalRoots a := Finset.mem_filter.mpr
      ⟨hr, by rw [d.metric_neg]; exact neg_pos.mpr hb⟩
    obtain ⟨u, hu⟩ := h.minus _ hr x (by rw [neg_neg]; exact hx)
    rw [hu, map_smul]
    exact congrArg (u • ·) (hproj_vec ⟨-b, ht⟩)
  have hcoeff_nonneg {b : F.P} {x : G.lie} (hx : F.T.Weight b x) (hb : 0 ≤ d.metric b a)
      (j : ι) : coeff j x = 0 := by
    apply hcoeff_ne j _ hx
    intro he
    rw [← he, d.metric_neg] at hb
    exact (not_le_of_gt (d.radical_metric j.property)) (neg_nonneg.mp hb)
  have hproj_nonneg {b : F.P} {x : G.lie} (hx : F.T.Weight b x) (hb : 0 ≤ d.metric b a) :
      proj x = 0 := by
    rw [hproj_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [hcoeff_nonneg hx hb, zero_smul]
  have hproj_upper {α : F.P} (hα : α ∈ d.roots) (t : K) (x : G.lie) (j : ι) :
      coeff j (localAd ((p.root α hα).plus.u t) (proj x)) =
        coeff j (localAd ((p.root α hα).plus.u t) x) := by
    obtain ⟨S, v, hv, he⟩ := F.T.ad_expansion x
    rw [← he, map_sum, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rcases lt_or_ge (d.metric b a) 0 with hn | hn
    · rw [hproj_neg (hv b hb).1 hn]
    rw [hproj_nonneg (hv b hb).1 hn, map_zero, map_zero]
    obtain ⟨N, _, he'⟩ := (p.root α hα).plus.expansion (v b)
    rw [he', map_sum]
    symm
    refine Finset.sum_eq_zero fun n _ => ?_
    have ht := (p.root α hα).plus.term_weight (hv b hb).1 n
    rw [map_smul, hcoeff_nonneg ht _, smul_zero]
    rw [d.metric_add, d.metric_smul]
    exact add_nonneg hn (mul_nonneg (by omega) (d.metric_of_dominant ha hα))
  have hproj_lower {α : F.P} (hα : α ∈ d.roots) (t : K) (j : ι) :
      proj (localAd ((p.root α hα).minus.u t) (vec j)) =
        localAd ((p.root α hα).minus.u t) (vec j) := by
    obtain ⟨N, _, he⟩ := (p.root α hα).minus.expansion (vec j)
    rw [he, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, hproj_neg ((p.root α hα).minus.term_weight (hwt j) n) _]
    rw [d.metric_add, d.metric_smul, d.metric_neg, d.metric_neg]
    exact add_neg_of_neg_of_nonpos (neg_neg_of_pos (d.radical_metric j.property))
      (mul_nonpos_of_nonneg_of_nonpos (by omega)
        (neg_nonpos.mpr (d.metric_of_dominant ha hα)))
  let mat (g : G.Point K) : Matrix ι ι K := Matrix.of fun j k => coeff j (localAd g (vec k))
  have hmat_one : mat 1 = 1 := by
    ext j k; simp only [mat, Matrix.of_apply, localAd_one, hdelta, Matrix.one_apply]
  have hmat_mul (g u : G.Point K) (j k : ι) :
      (mat g * mat u) j k = coeff j (localAd g (proj (localAd u (vec k)))) := by
    simp only [Matrix.mul_apply, mat, Matrix.of_apply, hproj_apply, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hmat_upper (g : G.Point K) {α : F.P} (hα : α ∈ d.roots) (t : K) :
      mat ((p.root α hα).plus.u t * g) = mat ((p.root α hα).plus.u t) * mat g := by
    ext j k; rw [hmat_mul, hproj_upper]; exact congrArg (coeff j) (localAd_mul _ _ _)
  have hmat_lower (g : G.Point K) {α : F.P} (hα : α ∈ d.roots) (t : K) :
      mat (g * (p.root α hα).minus.u t) = mat g * mat ((p.root α hα).minus.u t) := by
    ext j k; rw [hmat_mul, hproj_lower]; exact congrArg (coeff j) (localAd_mul _ _ _)
  have hdet_one {α : F.P} (par : F.Parameter α) (t : K)
      (he : mat (par.u t * par.u t) = mat (par.u t) * mat (par.u t)) : (mat (par.u t)).det = 1 := by
    have he' := congrArg Matrix.det he.symm
    rw [Matrix.det_mul, ← sq, show par.u t * par.u t = 1 from
      (congrArg (· * par.u t) (par.involution t).symm).trans (inv_mul_cancel _),
      hmat_one, Matrix.det_one] at he'
    apply frobenius_inj K 2
    rw [frobenius_def, map_one, he']
  have hdet_upper {u : G.Point K} (hu : u ∈ F.U) (g : G.Point K) :
      (mat (u * g)).det = (mat g).det := by
    have hm := p.upper hu
    clear hu
    induction hm using Submonoid.closure_induction generalizing g with
    | mem x hx =>
      obtain ⟨α, hα, t, rfl⟩ := hx
      rw [hmat_upper, Matrix.det_mul, hdet_one _ t (hmat_upper _ hα t), one_mul]
    | one => rw [one_mul]
    | mul x y _ _ hx hy => rw [mul_assoc, hx, hy]
  have hdet_lower {u : G.Point K} (hu : u ∈ F.Uminus) (g : G.Point K) :
      (mat (g * u)).det = (mat g).det := by
    have hm := p.lower hu
    clear hu
    induction hm using Submonoid.closure_induction generalizing g with
    | mem x hx =>
      obtain ⟨α, hα, t, rfl⟩ := hx
      rw [hmat_lower, Matrix.det_mul, hdet_one _ t (hmat_lower _ hα t), mul_one]
    | one => rw [mul_one]
    | mul x y _ _ hx hy => rw [← mul_assoc, hy, hx]
  have hdet_torus (g : G.Point K) (t : TorusPoints K F.rank) :
      (mat (g * F.T.τ t)).det = (character (-d.determinantWeight a) t : K) * (mat g).det := by
    have hm : mat (g * F.T.τ t) = mat g *
        Matrix.diagonal (fun j : ι => (character (-j.val) t : K)) := by
      ext j k
      rw [Matrix.mul_diagonal]
      simp only [mat, Matrix.of_apply, localAd_mul, hwt k t, map_smul, smul_eq_mul, mul_comm]
    rw [hm, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
    congr 1
    change ∏ j ∈ (d.radicalRoots a).attach, (character (-j.val) t : K) = _
    rw [Finset.prod_attach _ (fun j => (character (-j) t : K)), determinantWeight]
    induction d.radicalRoots a using Finset.induction_on with
    | empty => simp [character_zero]
    | @insert b s hb ih =>
      rw [Finset.prod_insert hb, Finset.sum_insert hb, ih, neg_add, character_add, Units.val_mul]
  let form : A := Matrix.det (Matrix.of fun j k : ι =>
    CharTwo.slice (coeff j) (localOrbitTensor (vec k)))
  have heval (g : G.Point K) : G.regular form g = (mat g).det := by
    change g.eval.toRingHom _ = _
    rw [show form = _ from rfl, RingHom.map_det]
    congr 1
    ext j k
    exact (slice_exchange (coeff j) g.eval.toLinearMap (localOrbitTensor (vec k))).symm.trans
      (congrArg (coeff j) (localOrbitTensor_slice g (vec k)))
  refine ⟨form, ?_, ?_, ?_, ?_⟩
  · rw [← G.regular_one, heval, hmat_one, Matrix.det_one]
  · intro u hu
    apply sep
    intro g
    change G.regular _ g = G.regular _ g
    rw [G.regular_left, heval, heval, hdet_upper (unipotents_inv hu)]
  · intro t
    apply sep
    intro g
    change G.regular _ g = G.regular _ g
    rw [G.regular_right, heval, hdet_torus, map_smul, Pi.smul_apply, heval, smul_eq_mul]
  · intro v hv
    apply sep
    intro g
    change G.regular _ g = G.regular _ g
    rw [G.regular_right, heval, heval, hdet_lower hv]

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Reduction on a nonempty face for ANY dominant `a : F.P`. -/
private theorem dominant_reduce (s : d.Signed) {a : F.P} (ha : d.Dominant a)
    (hn : (d.radicalRoots a).Nonempty) :
    ∃ (b : F.P) (m n : ℕ), d.Dominant b ∧ 0 < m ∧
      m • a = b + n • d.determinantWeight a ∧ d.radicalRoots b ⊂ d.radicalRoots a := by
  let bv (α : F.P) := Lattice.pair a (d.coroot α)
  let cv (α : F.P) := Lattice.pair (d.determinantWeight a) (d.coroot α)
  obtain ⟨α, hα, hmin⟩ := (d.radicalRoots a).exists_min_image (fun α => (bv α : ℚ) / cv α) hn
  have hc : 0 < cv α := s.determinant_pos ha hα
  have hb : 0 < bv α := (d.mem_radicalRoots.mp hα).2
  let j := cv α • a - bv α • d.determinantWeight a
  have hj (t : F.P) : Lattice.pair j (d.coroot t) = cv α * bv t - bv α * cv t := by
    rw [show j = _ from rfl, sub_pair, smul_pair, smul_pair]
  have hz (t : F.P) (ht : t ∈ d.roots) (ht' : t ∉ d.radicalRoots a) :
      Lattice.pair j (d.coroot t) = 0 := by
    have hh : bv t = 0 := le_antisymm (le_of_not_gt fun hp =>
      ht' (d.mem_radicalRoots.mpr ⟨ht, hp⟩)) (ha _ ht)
    have hc' : cv t = 0 := s.determinant_zero ha ht ht'
    rw [hj, hh, hc', mul_zero, mul_zero, sub_zero]
  have hd : d.Dominant j := by
    intro t ht
    by_cases ht' : t ∈ d.radicalRoots a
    · have hc' : 0 < cv t := s.determinant_pos ha ht'
      have he := (div_le_div_iff₀ (by exact_mod_cast hc : 0 < (cv α : ℚ))
        (by exact_mod_cast hc' : 0 < (cv t : ℚ))).mp (hmin t ht')
      rw [hj, sub_nonneg, mul_comm (cv α)]
      exact_mod_cast he
    · rw [hz t ht ht']
  refine ⟨j, (cv α).toNat, (bv α).toNat, hd, by omega, ?_, ?_⟩
  · rw [← natCast_zsmul, ← natCast_zsmul, Int.toNat_of_nonneg hc.le, Int.toNat_of_nonneg hb.le]
    exact (sub_add_cancel _ _).symm
  · have hsub : d.radicalRoots j ⊆ d.radicalRoots a := by
      intro t ht
      obtain ⟨ht, hp⟩ := d.mem_radicalRoots.mp ht
      exact by_contra fun ht' => hp.ne' (hz _ ht ht')
    refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨α, hα, fun hm => ?_⟩
    have he := (d.mem_radicalRoots.mp hm).2
    rw [hj, mul_comm, sub_self] at he
    exact lt_irrefl _ he

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Any finite-dimensional `F.T`-stable submodule of `A` under `G.regularL` admits a finite
weight basis. -/
private theorem finite_weight_basis (d : F.Data) (W : Submodule K A) [Module.Finite K W]
    (hW_T : ∀ t : TorusPoints K F.rank, ∀ w ∈ W, G.regularL (F.T.τ t) w ∈ W) :
    ∃ (ι : Type) (_ : Fintype ι) (wt : ι → F.P) (e : Module.Basis ι K W),
      ∀ (k : ι) (t : TorusPoints K F.rank),
        G.regularL (F.T.τ t) (e k).val = (character (wt k) t : K) • (e k).val := by
  classical
  have hW_proj (i : F.P) {w : A} (hw : w ∈ W) : d.regular_split.proj i w ∈ W :=
    d.regular_split.proj_mem (fun _ ⟨t, ht⟩ _ h => ht ▸ hW_T t _ h) hw i
  have := Module.Free.of_divisionRing K W
  let bW := Module.finBasis K W
  let S_wt : Finset F.P := Finset.univ.biUnion fun k => d.regular_split.support (bW k).val
  let Wi (i : S_wt) : Submodule K W :=
    (W ⊓ d.weights.eig G.regularL i.val).comap W.subtype
  have hWi_fin (i : S_wt) : Module.Finite K (Wi i) :=
    Module.Finite.of_injective (Wi i).subtype Subtype.val_injective
  have hWi_free (i : S_wt) : Module.Free K (Wi i) := Module.Free.of_divisionRing K (Wi i)
  have hWi_bas (i : S_wt) : ∃ (n : ℕ), Nonempty (Module.Basis (Fin n) K (Wi i)) :=
    ⟨Module.finrank K (Wi i), ⟨Module.finBasis K (Wi i)⟩⟩
  choose nWi hneWi using hWi_bas
  let eWi (i : S_wt) : Module.Basis (Fin (nWi i)) K (Wi i) := Classical.choice (hneWi i)
  let ι := Σ i : S_wt, Fin (nWi i)
  let vecW : ι → W := fun k => (eWi k.1 k.2).val
  have hvecW_eig (k : ι) (t : TorusPoints K F.rank) :
      G.regularL (F.T.τ t) (vecW k).val = (character k.1.val t : K) • (vecW k).val := by
    have hmem : (vecW k).val ∈ d.weights.eig G.regularL k.1.val := (eWi k.1 k.2).property.2
    have hw := (d.weights.mem_eig _).mp hmem (F.T.τ t) ⟨t, rfl⟩
    exact hw.trans (congrArg (· • _) (F.T.χ_apply k.1.val t))
  have hvecW_span : ⊤ ≤ Submodule.span K (Set.range vecW) := by
    intro w _
    have hw_exp : w.val = ∑ k, bW.repr w k • (bW k).val := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val (bW.sum_repr w).symm
    have hbk_sum (k : Fin (Module.finrank K W)) :
        (bW k).val = ∑ i ∈ S_wt, d.regular_split.proj i (bW k).val := by
      have hsub : d.regular_split.support (bW k).val ⊆ S_wt :=
        fun i hi => Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hi⟩
      conv_lhs => rw [← d.regular_split.sum_proj (bW k).val]
      exact Finset.sum_subset hsub fun i _ hi => d.regular_split.zero_outside hi
    have hw_sum : w.val = ∑ i ∈ S_wt, d.regular_split.proj i w.val := by
      calc
        w.val = ∑ k, bW.repr w k • ∑ i ∈ S_wt, d.regular_split.proj i (bW k).val := by
          rw [hw_exp]; exact Finset.sum_congr rfl fun k _ => by rw [← hbk_sum k]
        _ = ∑ i ∈ S_wt, ∑ k, bW.repr w k • d.regular_split.proj i (bW k).val := by
          simp_rw [Finset.smul_sum]; exact Finset.sum_comm
        _ = ∑ i ∈ S_wt, d.regular_split.proj i w.val := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hw_exp, map_sum]
          exact Finset.sum_congr rfl fun k _ => (map_smul _ _ _).symm
    have hw_eq : w = ∑ i : S_wt, (⟨d.regular_split.proj i.val w.val, hW_proj i.val w.property⟩ : W) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      change w.val = ∑ i ∈ S_wt.attach, d.regular_split.proj i.val w.val
      rw [Finset.sum_attach S_wt (fun i => d.regular_split.proj i w.val)]
      exact hw_sum
    rw [hw_eq]
    refine Submodule.sum_mem _ fun i _ => ?_
    let wi : Wi i := ⟨⟨d.regular_split.proj i.val w.val, hW_proj i.val w.property⟩,
      ⟨hW_proj i.val w.property, d.regular_split.weight_proj i.val w.val⟩⟩
    have hwi : wi.val = ∑ j, (eWi i).repr wi j • vecW ⟨i, j⟩ := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val ((eWi i).sum_repr wi).symm
    change wi.val ∈ _
    rw [hwi]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, j⟩, rfl⟩)
  have hvecW_indep : LinearIndependent K vecW := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_val : ∑ i : S_wt, (∑ j, c ⟨i, j⟩ • (vecW ⟨i, j⟩).val) = 0 := by
      have h1 := congrArg Subtype.val hc
      rw [Submodule.coe_sum, Submodule.coe_zero, Fintype.sum_sigma] at h1
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h1
    have hpiece_eig (i : S_wt) :
        (∑ j, c ⟨i, j⟩ • (vecW ⟨i, j⟩).val) ∈ d.weights.eig G.regularL i.val :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (eWi i j).property.2
    intro ⟨i, j⟩
    have hi0 : ∑ j', c ⟨i, j'⟩ • (vecW ⟨i, j'⟩).val = 0 := by
      have hproj := congrArg (d.regular_split.proj i.val) hc_val
      rw [map_zero, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at hproj
      · rwa [d.regular_split.proj_same (hpiece_eig i)] at hproj
      · intro i' _ hi'
        exact d.regular_split.proj_other (fun he => hi' (Subtype.ext he.symm)) (hpiece_eig i')
    have hwi0 : ∑ j', c ⟨i, j'⟩ • eWi i j' = 0 := by
      apply Subtype.ext; apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_sum, Submodule.coe_zero, Submodule.coe_zero]
      simpa only [Submodule.coe_smul] using hi0
    have hrepr := congrArg (fun x : Wi i => (eWi i).repr x j) hwi0
    rw [map_sum, map_zero, Finsupp.zero_apply] at hrepr
    change (Finsupp.lapply (R := K) j) (∑ j', (eWi i).repr (c ⟨i, j'⟩ • eWi i j')) = 0 at hrepr
    rw [map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at hrepr
    · change ((eWi i).repr (c ⟨i, j⟩ • eWi i j)) j = 0 at hrepr
      rwa [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one] at hrepr
    · intro j' _ hj'
      change ((eWi i).repr (c ⟨i, j'⟩ • eWi i j')) j = 0
      rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hj'),
        smul_zero]
  let e : Module.Basis ι K W := Module.Basis.mk hvecW_indep hvecW_span
  refine ⟨ι, inferInstance, fun k => k.1.val, e, fun k t => ?_⟩
  rw [show e k = vecW k from Module.Basis.mk_apply hvecW_indep hvecW_span k]
  exact hvecW_eig k t

/-- Base case: if `a : F.P` pairs trivially with every positive coroot, then a positive
multiple of `a` is realized by the determinant character on a finite-dimensional left-regular
submodule of `A`, hence `F.Realized a` by saturation. -/
private theorem central_realized (red : G.Reductive) {p : d.RootGroups}
    (hs : p.RootSpaces) (hc : F.T.SelfCentralizing)
    {a : F.P} (hzero : ∀ α ∈ d.roots, Lattice.pair a (d.coroot α) = 0) :
    F.Realized a := by
  classical
  let := red.domain
  let := red.normal
  let sep := G.separating_of_smooth red.smooth
  have hσ_inv (x : A) : G.σ (G.σ x) = x := by
    apply sep; intro h
    rw [← Point.inv_eval, ← Point.inv_eval, inv_inv]
  have hregR_eq (g : G.Point K) (x : A) : G.regularR g x = G.σ (G.regularL g (G.σ x)) := by
    apply sep
    intro h
    change G.regular (G.regularR g x) h = h.eval (G.σ (G.regularL g (G.σ x)))
    rw [G.regular_right, G.regular_apply, ← Point.inv_eval]
    change (h * g).eval x = G.regular (G.regularL g (G.σ x)) h⁻¹
    rw [G.regular_left, G.regular_apply, ← Point.inv_eval, mul_inv_rev, inv_inv, inv_inv]
  have hcentral_comm (k : Fin F.rank) (z : Kˣ) (x : A) :
      G.regularL (F.T.τ (cocharacter (d.central k) z))⁻¹ x =
        G.regularR (F.T.τ (cocharacter (d.central k) z)) x := by
    apply sub_eq_zero.mp
    apply hs.dense_product hc
    intro u hu t ht v hv
    have hcomm : d.CommutesCentral (u * t * v) :=
      d.commutesCentral.mul_mem
        (d.commutesCentral.mul_mem (p.upper_commutes hu) (d.torus_commutes ht))
        (p.lower_commutes hv)
    change (u * t * v).eval (G.regularL _ x - G.regularR _ x) = 0
    rw [map_sub, ← G.regular_apply, ← G.regular_apply, G.regular_left, G.regular_right, inv_inv,
      G.regular_apply, G.regular_apply, hcomm k z, sub_self]
  let b₀ : A := G.σ (F.T.charLift (-a))
  let f₀ : A := G.σ (d.regular_split.proj (-a) b₀)
  have hf₀_right (t : TorusPoints K F.rank) :
      G.regularR (F.T.τ t) f₀ = (character (-a) t : K) • f₀ := by
    rw [hregR_eq, show G.σ f₀ = d.regular_split.proj (-a) b₀ from hσ_inv _]
    have hw := (d.weights.mem_eig _).mp (d.regular_split.weight_proj (-a) b₀) (F.T.τ t) ⟨t, rfl⟩
    rw [show d.weights.χ (-a) (F.T.τ t) = (character (-a) t : K) from F.T.χ_apply (-a) t] at hw
    rw [hw, map_smul]
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    have hproj0 : d.regular_split.proj (-a) b₀ = 0 := by
      have := congrArg G.σ h0
      rwa [hσ_inv, map_zero] at this
    let S := insert (-a) (d.regular_split.support b₀)
    have hcoeff := Lattice.coefficient_eq (K := K) S
      (fun i => G.ε (d.regular_split.proj i b₀))
      (fun i => if i = -a then (1 : K) else 0) (fun t => ?_) (-a) (Finset.mem_insert_self _ _)
    · rw [hproj0, map_zero, ite_eq_left rfl] at hcoeff
      exact zero_ne_one hcoeff
    · simp only [smul_eq_mul]
      have hrhs : (∑ i ∈ S, (character i t : K) * if i = -a then (1 : K) else 0) =
          (character (-a) t : K) := by
        rw [Finset.sum_eq_single_of_mem (-a) (Finset.mem_insert_self _ _), ite_eq_left rfl, mul_one]
        intro j _ hj; rw [ite_eq_right hj, mul_zero]
      rw [hrhs]
      have hsum : ∑ i ∈ S, d.regular_split.proj i b₀ = b₀ :=
        (Finset.sum_subset (Finset.subset_insert _ _) fun i _ hi =>
          d.regular_split.zero_outside hi).symm.trans (d.regular_split.sum_proj b₀)
      have heval : (F.T.τ t).eval (F.T.charLift (-a)) =
          ∑ i ∈ S, (character i t : K) * G.ε (d.regular_split.proj i b₀) := by
        have hb : F.T.charLift (-a) = G.σ b₀ := (hσ_inv _).symm
        conv_lhs => rw [hb, ← hsum]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Point.inv_eval]
        have h1 : (F.T.τ t)⁻¹.eval (d.regular_split.proj i b₀) =
            G.ε (G.regularL (F.T.τ t) (d.regular_split.proj i b₀)) := by
          rw [← G.regular_one, G.regular_left, mul_one, G.regular_apply]
        have hw := (d.weights.mem_eig _).mp (d.regular_split.weight_proj i b₀) (F.T.τ t) ⟨t, rfl⟩
        rw [show d.weights.χ i (F.T.τ t) = (character i t : K) from F.T.χ_apply i t] at hw
        rw [h1, hw, map_smul, smul_eq_mul]
      rw [← heval, F.T.charLift_eval]
  let W : Submodule K A := Submodule.span K (Set.range fun g : G.Point K => G.regularL g f₀)
  have hf₀_W : f₀ ∈ W := Submodule.subset_span ⟨1, by
    change G.regularL 1 f₀ = f₀; rw [map_one]; rfl⟩
  have hW_left (g : G.Point K) {w : A} (hw : w ∈ W) : G.regularL g w ∈ W := by
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      rw [← mul_apply_eq_comp, ← map_mul]
      exact Submodule.subset_span ⟨g * h, rfl⟩
    | zero => rw [map_zero]; exact W.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact W.smul_mem c hx
  have hW_right (t : TorusPoints K F.rank) {w : A} (hw : w ∈ W) :
      G.regularR (F.T.τ t) w = (character (-a) t : K) • w := by
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      have hcomm : G.regularR (F.T.τ t) (G.regularL g f₀) = G.regularL g (G.regularR (F.T.τ t) f₀) := by
        apply sep; intro h
        change G.regular _ h = G.regular _ h
        rw [G.regular_right, G.regular_left, G.regular_left, G.regular_right, mul_assoc]
      rw [hcomm, hf₀_right t, map_smul]
    | zero => rw [map_zero, smul_zero]
    | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
    | smul c x _ hx => rw [map_smul, hx, smul_comm]
  have hW_fin : Module.Finite K W := by
    obtain ⟨S, hS⟩ := TensorProduct.exists_finset (G.Δ f₀)
    have hle : W ≤ Submodule.span K (S.image Prod.snd : Set A) := by
      rw [Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      have hgl : G.regularL g f₀ = ∑ q ∈ S, g⁻¹.eval q.1 • q.2 := by
        apply sep; intro h
        rw [← G.regular_apply, G.regular_left, G.regular_apply, Point.mul_eval, hS,
          map_sum, map_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Algebra.TensorProduct.productMap_apply_tmul, map_smul, smul_eq_mul]
      change G.regularL g f₀ ∈ _
      rw [hgl]
      exact Submodule.sum_mem _ fun q hq =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.mpr ⟨q, hq, rfl⟩))
    have hfin_big : Module.Finite K (Submodule.span K (S.image Prod.snd : Set A)) :=
      Module.Finite.span_of_finite K (Finset.finite_toSet _)
    exact Module.Finite.of_injective
      (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  obtain ⟨ι, _, wt, e, he_eig⟩ := finite_weight_basis d W (fun t _ hw => hW_left (F.T.τ t) hw)
  have hn_pos : 0 < Fintype.card ι := by
    rw [Fintype.card_pos_iff]
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hw0 : (⟨f₀, hf₀_W⟩ : W) = 0 := by
      rw [← e.sum_repr ⟨f₀, hf₀_W⟩, Finset.sum_eq_zero (fun k _ => (hempty.false k).elim)]
    exact hf₀_ne (congrArg Subtype.val hw0)
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let projW : A →ₗ[K] W := W.projectionOnto W' hW'
  let φ (i : ι) : A →ₗ[K] K := (e.coord i).comp projW
  have hφ_W (i : ι) (w : W) : φ i w.val = e.repr w i := by
    change e.coord i (W.projectionOnto W' hW' w.val) = e.repr w i
    rw [Submodule.projectionOnto_apply_left hW' w]
    rfl
  choose Sj hSj using fun j : ι => TensorProduct.exists_finset (G.Δ (e j).val)
  let matA : Matrix ι ι A := Matrix.of fun i j => ∑ q ∈ Sj j, φ i q.2 • q.1
  let χ : A := Matrix.det matA
  let M (g : G.Point K) : Matrix ι ι K := Matrix.of fun i j =>
    e.repr ⟨G.regularL g⁻¹ (e j).val, hW_left g⁻¹ (e j).property⟩ i
  have hM_eval (g : G.Point K) (i j : ι) : g.eval (matA i j) = M g i j := by
    change g.eval (∑ q ∈ Sj j, φ i q.2 • q.1) =
      e.repr ⟨G.regularL g⁻¹ (e j).val, hW_left g⁻¹ (e j).property⟩ i
    have hgl : G.regularL g⁻¹ (e j).val = ∑ q ∈ Sj j, g.eval q.1 • q.2 := by
      apply sep; intro h
      rw [← G.regular_apply, G.regular_left, inv_inv, G.regular_apply, Point.mul_eval, hSj j,
        map_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_smul, smul_eq_mul]
    rw [← hφ_W i ⟨G.regularL g⁻¹ (e j).val, hW_left g⁻¹ (e j).property⟩]
    change g.eval (∑ q ∈ Sj j, φ i q.2 • q.1) = φ i (G.regularL g⁻¹ (e j).val)
    rw [hgl, map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  have hχ_eval (g : G.Point K) : g.eval χ = (M g).det := by
    change g.eval.toRingHom (Matrix.det matA) = (M g).det
    rw [RingHom.map_det]
    congr 1; ext i j; exact hM_eval g i j
  have hM_one : M 1 = 1 := by
    ext i j
    simp only [M, Matrix.of_apply, inv_one, Matrix.one_apply]
    have h1 : (⟨G.regularL 1 (e j).val, hW_left 1 (e j).property⟩ : W) = e j :=
      Subtype.ext (by change G.regularL 1 (e j).val = (e j).val; rw [map_one]; rfl)
    rw [h1, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hM_mul (g h : G.Point K) : M (g * h) = M h * M g := by
    ext i j
    simp only [Matrix.mul_apply, M, Matrix.of_apply]
    have hrep : (⟨G.regularL g⁻¹ (e j).val, hW_left g⁻¹ (e j).property⟩ : W) =
        ∑ k, e.repr ⟨G.regularL g⁻¹ (e j).val, hW_left g⁻¹ (e j).property⟩ k • e k :=
      (e.sum_repr _).symm
    have h1 : G.regularL g⁻¹ (e j).val =
        ∑ k, e.repr ⟨G.regularL g⁻¹ (e j).val, hW_left g⁻¹ (e j).property⟩ k • (e k).val := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hrep
    have hval : G.regularL (g * h)⁻¹ (e j).val =
        ∑ k, e.repr ⟨G.regularL g⁻¹ (e j).val, hW_left g⁻¹ (e j).property⟩ k •
          G.regularL h⁻¹ (e k).val := by
      rw [mul_inv_rev, map_mul, mul_apply_eq_comp]
      conv_lhs => rw [h1]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => map_smul _ _ _
    have hW_eq : (⟨G.regularL (g * h)⁻¹ (e j).val, hW_left (g * h)⁻¹ (e j).property⟩ : W) =
        ∑ k, e.repr ⟨G.regularL g⁻¹ (e j).val, hW_left g⁻¹ (e j).property⟩ k •
          (⟨G.regularL h⁻¹ (e k).val, hW_left h⁻¹ (e k).property⟩ : W) := by
      apply Subtype.ext; simpa only [Submodule.coe_sum, Submodule.coe_smul] using hval
    change (Finsupp.lapply (R := K) i) (e.repr _) = _
    rw [hW_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => by
      change (e.repr _ : ι →₀ K) i = _
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  have hχ_one : (1 : G.Point K).eval χ = 1 := by rw [hχ_eval, hM_one, Matrix.det_one]
  have hχ_mul (g h : G.Point K) : (g * h).eval χ = g.eval χ * h.eval χ := by
    rw [hχ_eval, hM_mul, Matrix.det_mul, mul_comm, ← hχ_eval, ← hχ_eval]
  have hχ_unip {u : G.Point K} (hu : ∃ m : ℕ, u ^ (2 ^ m : ℕ) = 1) : u.eval χ = 1 := by
    obtain ⟨m, hm⟩ := hu
    have hpow : ∀ n : ℕ, (u ^ n).eval χ = u.eval χ ^ n := fun n => by
      induction n with
      | zero => rw [pow_zero, pow_zero, hχ_one]
      | succ n ih => rw [pow_succ, pow_succ, hχ_mul, ih]
    apply iterateFrobenius_inj K 2 m
    rw [iterateFrobenius_def, iterateFrobenius_def, one_pow, ← hpow, hm, hχ_one]
  let ν : F.P := ∑ k : ι, wt k
  have hχ_torus (t : TorusPoints K F.rank) : (F.T.τ t).eval χ = (character (-ν) t : K) := by
    have hM_diag : M (F.T.τ t) = Matrix.diagonal (fun k : ι => (character (-wt k) t : K)) := by
      ext i j
      simp only [M, Matrix.of_apply, Matrix.diagonal_apply]
      have hact : (⟨G.regularL (F.T.τ t)⁻¹ (e j).val, hW_left _ (e j).property⟩ : W) =
          (character (-wt j) t : K) • e j :=
        Subtype.ext (show G.regularL (F.T.τ t)⁻¹ (e j).val = (character (-wt j) t : K) • (e j).val by
          rw [← map_inv, he_eig j t⁻¹, character_inv, character_neg])
      rw [hact, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
        smul_eq_mul, mul_boole]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [hχ_eval, hM_diag, Matrix.det_diagonal]
    have hprod (S : Finset ι) : (∏ k ∈ S, (character (-wt k) t : K)) =
        (character (-(∑ k ∈ S, wt k)) t : K) := by
      induction S using Finset.induction_on with
      | empty => simp [character_zero]
      | @insert k s hk ih =>
        rw [Finset.prod_insert hk, Finset.sum_insert hk, ih, neg_add, character_add, Units.val_mul]
    exact hprod Finset.univ
  have hν_eq : ν = Fintype.card ι • a := by
    apply d.coroots_central_ext
    · intro α hα
      rw [← natCast_zsmul, smul_pair, hzero α hα, mul_zero]
      obtain ⟨nα, hnα⟩ := (d.reflection α hα).2
      apply neg_eq_zero.mp
      apply powers_separate (K := K)
      intro z
      obtain ⟨t, ht⟩ := root_value hα z
      have h2 := congrArg (fun g : G.Point K => g.eval χ) (hnα t)
      have hconj : (nα⁻¹ * F.T.τ t * nα).eval χ = (F.T.τ t).eval χ := by
        have hinv : nα⁻¹.eval χ * nα.eval χ = 1 := by
          rw [← hχ_mul, inv_mul_cancel, hχ_one]
        rw [hχ_mul, hχ_mul, mul_comm (nα⁻¹.eval χ), mul_assoc, hinv, mul_one]
      rw [hconj, hχ_torus, hχ_torus, character_mul, character_inv, Units.val_mul] at h2
      have hnz : (character (-ν) t : K) ≠ 0 := Units.ne_zero _
      have hinv1 : ((character (-ν) (cocharacter (d.coroot α) (character α t)))⁻¹ : Kˣ) = 1 :=
        Units.ext (mul_left_cancel₀ hnz (h2.symm.trans (mul_one _).symm))
      rw [inv_eq_one, ht, character_pair, neg_pair] at hinv1
      exact hinv1
    · intro k
      rw [← natCast_zsmul, smul_pair]
      apply neg_inj.mp
      apply sub_eq_zero.mp
      apply powers_separate (K := K)
      intro z
      let tz := cocharacter (d.central k) z
      have hM_sc : M (F.T.τ tz) = (character (-a) tz : K) • (1 : Matrix ι ι K) := by
        ext i j
        simp only [M, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_boole]
        have hact : (⟨G.regularL (F.T.τ tz)⁻¹ (e j).val, hW_left _ (e j).property⟩ : W) =
            (character (-a) tz : K) • e j :=
          Subtype.ext (show G.regularL (F.T.τ tz)⁻¹ (e j).val = (character (-a) tz : K) • (e j).val by
            rw [hcentral_comm k z (e j).val, hW_right tz (e j).property])
        rw [hact, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
          smul_eq_mul, mul_boole]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      have h1 := hχ_torus tz
      rw [hχ_eval, hM_sc, Matrix.det_smul, Matrix.det_one, mul_one] at h1
      have h2 : (character (-ν) tz : K) = (z ^ (-Lattice.pair ν (d.central k)) : Kˣ) := by
        rw [character_pair, neg_pair]
      have h3 : (character (-a) tz : K) ^ Fintype.card ι =
          (z ^ (-((Fintype.card ι : ℤ) * Lattice.pair a (d.central k))) : Kˣ) := by
        rw [character_pair, neg_pair, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
          neg_mul, mul_comm]
      rw [h2, h3] at h1
      have hu : z ^ (-Lattice.pair ν (d.central k)) =
          z ^ (-((Fintype.card ι : ℤ) * Lattice.pair a (d.central k))) := Units.ext h1.symm
      rw [zpow_sub, hu, mul_inv_cancel]
  have hminor : F.Minor (Fintype.card ι • a) χ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← G.regular_one]; exact hχ_one
    · intro u hu
      apply sep; intro g
      rw [← G.regular_apply, G.regular_left, G.regular_apply, hχ_mul,
        hχ_unip (unipotents_inv hu).2, one_mul]
    · intro t
      apply sep; intro g
      rw [← G.regular_apply, G.regular_right, G.regular_apply, map_smul, smul_eq_mul,
        hχ_mul, hχ_torus, hν_eq, mul_comm]
    · intro v hv
      apply sep; intro g
      rw [← G.regular_apply, G.regular_right, G.regular_apply, hχ_mul, hχ_unip hv.2, mul_one]
  exact hs.saturate hc red.smooth hn_pos ⟨χ, hminor⟩

/-- Every dominant weight `lam` (`d.Dominant lam`) is realized by a principal minor `F.Minor lam`. -/
theorem all_dominant_realized (red : G.Reductive) (F : G.Flag) (d : F.Data)
    {lam : F.P} (hlam : d.Dominant lam) : F.Realized lam := by
  let := red.domain
  let := red.normal
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let p := rank.rootGroups hr
  have hs : p.RootSpaces := rank.spaces hr
  suffices ∀ n : ℕ, ∀ μ : F.P, d.Dominant μ → (d.radicalRoots μ).card < n → F.Realized μ from
    this ((d.radicalRoots lam).card + 1) lam hlam (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro μ hμ hcard
    rcases (d.radicalRoots μ).eq_empty_or_nonempty with hemp | hne
    · refine central_realized red hs rank.central fun α hα => ?_
      exact le_antisymm (le_of_not_gt fun hpos =>
        Finset.notMem_empty α (hemp ▸ d.mem_radicalRoots.mpr ⟨hα, hpos⟩)) (hμ α hα)
    · obtain ⟨ν, m, l, hν, hm, hmul, hss⟩ := dominant_reduce hs.support.signed hμ hne
      have hlt := Finset.card_lt_card hss
      apply hs.saturate rank.central red.smooth hm
      rw [hmul]
      exact (ih ν hν (by omega)).add ((dominant_determinant_realized red hs hμ).nsmul l)

/-- Uniqueness of the principal minor `F.Minor lam x`. -/
theorem minor_unique (red : G.Reductive) (F : G.Flag) (d : F.Data) {lam : F.P} {x y : A}
    (hx : F.Minor lam x) (hy : F.Minor lam y) : x = y := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  have hs := rank.spaces hr
  apply sub_eq_zero.mp
  apply hs.dense_product rank.central
  rintro u hu _ ⟨t, rfl⟩ v hv
  change (u * F.T.τ t * v).eval (x - y) = 0
  rw [map_sub, hx.at_product hu t hv, hy.at_product hu t hv, sub_self]

/-- The unique principal minor `x_lam ∈ A` for a dominant weight `lam`. -/
def principalMinor (red : G.Reductive) (F : G.Flag) (d : F.Data) (lam : F.P)
    (hlam : d.Dominant lam) : A :=
  (all_dominant_realized red F d hlam).choose

theorem principalMinor_spec (red : G.Reductive) (F : G.Flag) (d : F.Data) (lam : F.P)
    (hlam : d.Dominant lam) : F.Minor lam (principalMinor red F d lam hlam) :=
  (all_dominant_realized red F d hlam).choose_spec

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem dominant_zero (d : F.Data) : d.Dominant 0 :=
  fun _ _ => by rw [zero_pair]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem dominant_add {lam μ : F.P} (hlam : d.Dominant lam) (hμ : d.Dominant μ) :
    d.Dominant (lam + μ) :=
  fun b hb => by rw [add_pair]; exact add_nonneg (hlam b hb) (hμ b hb)

theorem dominant_star (red : G.Reductive) (F : G.Flag) (d : F.Data)
    {lam : F.P} (hlam : d.Dominant lam) : d.Dominant (-d.w₀ lam) := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  have hs := rank.spaces hr
  have hopp : d.Opposes := hs.opposition rank.central
  have hw := hs.longestRepresentative rank.central
  intro α hα
  have h1 := hopp.pair hw lam (-d.w₀ α) (hopp α hα)
  rw [map_neg, hw.involution, neg_neg] at h1
  rw [h1]
  exact hlam (-d.w₀ α) (hopp α hα)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem degree_nonneg_of_dominant {lam : F.P} (hlam : d.Dominant lam) : 0 ≤ d.degree lam := by
  rw [d.degree_sum]
  exact Finset.sum_nonneg fun b hb => hlam b (d.recursion.subset hb)

theorem degree_star (red : G.Reductive) (F : G.Flag) (d : F.Data) (lam : F.P) :
    d.degree (-d.w₀ lam) = d.degree lam := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  have hs := rank.spaces hr
  have hopp : d.Opposes := hs.opposition rank.central
  have hw := hs.longestRepresentative rank.central
  have hexp : d.Expansion := hs.lattice rank.central
  rw [d.degree_sum, d.degree_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hbΓ : b ∈ d.Γ := hexp.root_gamma hw.involutive b hb
  have hwb : -d.w₀ b = b := ((d.mem_Γ b).mp hbΓ).symm
  rw [← hopp.pair hw lam b (d.recursion.subset hb), hwb]

theorem principalMinor_left_torus (red : G.Reductive) (F : G.Flag) (d : F.Data)
    {lam : F.P} (hlam : d.Dominant lam) (s : TorusPoints K F.rank) :
    G.regularL (F.T.τ s) (principalMinor red F d lam hlam) =
      (character lam s : K) • principalMinor red F d lam hlam := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  have hs := rank.spaces hr
  have hm := principalMinor_spec red F d lam hlam
  apply sub_eq_zero.mp
  apply hs.dense_product rank.central
  rintro u hu _ ⟨t, rfl⟩ v hv
  change (u * F.T.τ t * v).eval (G.regularL (F.T.τ s) _ - (character lam s : K) • _) = 0
  rw [map_sub, ← G.regular_apply, G.regular_left, G.regular_apply, map_smul, smul_eq_mul,
    hm.at_product hu t hv]
  have hre : (F.T.τ s)⁻¹ * (u * F.T.τ t * v) =
      ((F.T.τ s)⁻¹ * u * F.T.τ s) * F.T.τ (s⁻¹ * t) * v := by
    rw [map_mul, map_inv]; group
  have hu' : (F.T.τ s)⁻¹ * u * F.T.τ s ∈ F.U := F.normalize (t := F.T.τ s) ⟨s, rfl⟩ hu
  rw [hre, hm.at_product hu' (s⁻¹ * t) hv, character_mul, character_inv, character_neg, inv_inv,
    Units.val_mul, sub_self]

end AllDominant

/-! ### 2. Normalized extremal matrix coefficients `a_lam`, exact ordinary order `d(lam)`, and initial forms `p_lam` -/

section ExtremalCoefficients

variable {G : AffineGroup K A} (red : G.Reductive) (F : G.Flag) (d : F.Data)
  (r : d.CascadeParameters)

/-- The normalized extremal matrix coefficient `a_lam := G.regularR r.n x_lam` (`a_lam(r.n) = 1`). -/
def extremalCoeff (lam : F.P) (hlam : d.Dominant lam) : A :=
  G.regularR r.n (principalMinor red F d lam hlam)

theorem extremalCoeff_eval (lam : F.P) (hlam : d.Dominant lam) (g : G.Point K) :
    g.eval (extremalCoeff red F d r lam hlam) = (g * r.n).eval (principalMinor red F d lam hlam) := by
  rw [extremalCoeff, ← G.regular_apply, G.regular_right, G.regular_apply]

theorem extremalCoeff_at_n (lam : F.P) (hlam : d.Dominant lam) :
    r.n.eval (extremalCoeff red F d r lam hlam) = 1 := by
  obtain ⟨hinv, _, _, _⟩ := r.manuscript red
  rw [extremalCoeff_eval, show r.n * r.n = 1 by simpa [sq] using hinv,
    Point.one_eval, Algebra.algebraMap_self_apply]
  exact (principalMinor_spec red F d lam hlam).norm

theorem extremalCoeff_zero : extremalCoeff red F d r 0 (dominant_zero d) = 1 := by
  have h1 : principalMinor red F d 0 (dominant_zero d) = 1 :=
    minor_unique red F d (principalMinor_spec red F d 0 (dominant_zero d)) (Minor.one F)
  rw [extremalCoeff, h1]
  exact map_one (G.rightPull r.n)

theorem extremalCoeff_mul {lam μ : F.P} (hlam : d.Dominant lam) (hμ : d.Dominant μ) :
    extremalCoeff red F d r lam hlam * extremalCoeff red F d r μ hμ =
      extremalCoeff red F d r (lam + μ) (dominant_add hlam hμ) := by
  have hmul : principalMinor red F d lam hlam * principalMinor red F d μ hμ =
      principalMinor red F d (lam + μ) (dominant_add hlam hμ) :=
    minor_unique red F d
      ((principalMinor_spec red F d lam hlam).mul (principalMinor_spec red F d μ hμ))
      (principalMinor_spec red F d (lam + μ) (dominant_add hlam hμ))
  rw [extremalCoeff, extremalCoeff, extremalCoeff, ← hmul]
  exact (map_mul (G.rightPull r.n) _ _).symm

theorem extremalCoeff_left_upper {lam : F.P} (hlam : d.Dominant lam) {u : G.Point K} (hu : u ∈ F.U) :
    G.regularL u (extremalCoeff red F d r lam hlam) = extremalCoeff red F d r lam hlam := by
  apply G.separating_of_smooth red.smooth
  intro g
  rw [← G.regular_apply, G.regular_left, G.regular_apply, extremalCoeff_eval, extremalCoeff_eval,
    mul_assoc]
  have h1 := congrArg (fun a : A => (g * r.n).eval a)
    ((principalMinor_spec red F d lam hlam).upper u hu)
  rwa [← G.regular_apply, G.regular_left, G.regular_apply] at h1

theorem extremalCoeff_right_upper {lam : F.P} (hlam : d.Dominant lam) {u : G.Point K} (hu : u ∈ F.U) :
    G.regularR u (extremalCoeff red F d r lam hlam) = extremalCoeff red F d r lam hlam := by
  obtain ⟨hinv, _, _, _⟩ := r.manuscript red
  have hform := r.formulas red
  have huM : r.n⁻¹ * u * r.n ∈ F.Uminus := by
    refine ⟨(hform.opposite u).mp hu.1, ?_⟩
    obtain ⟨m, hm⟩ := hu.2
    refine ⟨m, ?_⟩
    have hconj_pow : ∀ k : ℕ, (r.n⁻¹ * u * r.n) ^ k = r.n⁻¹ * u ^ k * r.n := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, ih]; group
    rw [hconj_pow, hm, mul_one, inv_mul_cancel]
  apply G.separating_of_smooth red.smooth
  intro g
  rw [← G.regular_apply, G.regular_right, G.regular_apply, extremalCoeff_eval, extremalCoeff_eval,
    show g * u * r.n = g * r.n * (r.n⁻¹ * u * r.n) by group]
  have h1 := congrArg (fun a : A => (g * r.n).eval a)
    ((principalMinor_spec red F d lam hlam).lower _ huM)
  rwa [← G.regular_apply, G.regular_right, G.regular_apply] at h1

theorem extremalCoeff_left_torus {lam : F.P} (hlam : d.Dominant lam) (s : TorusPoints K F.rank) :
    G.regularL (F.T.τ s) (extremalCoeff red F d r lam hlam) =
      (character lam s : K) • extremalCoeff red F d r lam hlam := by
  apply G.separating_of_smooth red.smooth
  intro g
  rw [← G.regular_apply, G.regular_left, G.regular_apply, extremalCoeff_eval, map_smul, smul_eq_mul,
    extremalCoeff_eval, mul_assoc]
  have h1 := congrArg (fun a : A => (g * r.n).eval a) (principalMinor_left_torus red F d hlam s)
  rwa [← G.regular_apply, G.regular_left, G.regular_apply, map_smul, smul_eq_mul] at h1

theorem extremalCoeff_right_torus {lam : F.P} (hlam : d.Dominant lam) (s : TorusPoints K F.rank) :
    G.regularR (F.T.τ s) (extremalCoeff red F d r lam hlam) =
      (character (-d.w₀ lam) s : K) • extremalCoeff red F d r lam hlam := by
  have hform := r.formulas red
  obtain ⟨s', hs', hch⟩ := hform.representative s
  apply G.separating_of_smooth red.smooth
  intro g
  rw [← G.regular_apply, G.regular_right, G.regular_apply, extremalCoeff_eval, map_smul, smul_eq_mul,
    extremalCoeff_eval, show g * F.T.τ s * r.n = g * r.n * (r.n⁻¹ * F.T.τ s * r.n) by group, hs']
  have h1 := congrArg (fun a : A => (g * r.n).eval a)
    ((principalMinor_spec red F d lam hlam).torus s')
  rw [← G.regular_apply, G.regular_right, G.regular_apply, map_smul, smul_eq_mul] at h1
  rw [h1, character_neg, character_neg, show character (d.w₀ lam) s = character lam s' from hch lam]

theorem extremalCoeff_conjugation_upper {lam : F.P} (hlam : d.Dominant lam)
    {u : G.Point K} (hu : u ∈ F.U) :
    G.conjugation.act u (extremalCoeff red F d r lam hlam) = extremalCoeff red F d r lam hlam := by
  apply G.separating_of_smooth red.smooth
  intro g
  rw [G.conjugation_act, ← Hom.point_eval, conjugate_at]
  have h1 := congrArg (fun a : A => (u⁻¹ * g).eval a) (extremalCoeff_right_upper red F d r hlam hu)
  rw [← G.regular_apply, G.regular_right, G.regular_apply] at h1
  rw [h1]
  have h2 := congrArg (fun a : A => g.eval a) (extremalCoeff_left_upper red F d r hlam hu)
  rwa [← G.regular_apply, G.regular_left, G.regular_apply] at h2

theorem extremalCoeff_conjugation_torus {lam : F.P} (hlam : d.Dominant lam)
    (s : TorusPoints K F.rank) :
    G.conjugation.act (F.T.τ s) (extremalCoeff red F d r lam hlam) =
      (character (lam + (-d.w₀ lam)) s : K) • extremalCoeff red F d r lam hlam := by
  apply G.separating_of_smooth red.smooth
  intro g
  rw [G.conjugation_act, ← Hom.point_eval, conjugate_at, map_smul, smul_eq_mul]
  have h1 := congrArg (fun a : A => ((F.T.τ s)⁻¹ * g).eval a)
    (extremalCoeff_right_torus red F d r hlam s)
  rw [← G.regular_apply, G.regular_right, G.regular_apply, map_smul, smul_eq_mul] at h1
  rw [h1]
  have h2 := congrArg (fun a : A => g.eval a) (extremalCoeff_left_torus red F d r hlam s)
  rw [← G.regular_apply, G.regular_left, G.regular_apply, map_smul, smul_eq_mul] at h2
  rw [h2, character_add, Units.val_mul]
  ring

/-- Inversion swaps `a_lam` and `a_{lam^*}` (`lam^* = -d.w₀ lam`). -/
theorem extremalCoeff_inv {lam : F.P} (hlam : d.Dominant lam) :
    G.σ (extremalCoeff red F d r lam hlam) =
      extremalCoeff red F d r (-d.w₀ lam) (dominant_star red F d hlam) := by
  obtain ⟨hinv, _, _, _⟩ := r.manuscript red
  have hform := r.formulas red
  have hn_sq : r.n * r.n = 1 := by simpa [sq] using hinv
  have hn_inv : r.n⁻¹ = r.n := inv_eq_of_mul_eq_one_right hn_sq
  let y : A := G.regularR r.n (G.σ (extremalCoeff red F d r lam hlam))
  have hy_eval (g : G.Point K) : g.eval y = (r.n⁻¹ * g⁻¹ * r.n).eval (principalMinor red F d lam hlam) := by
    rw [show y = _ from rfl, ← G.regular_apply, G.regular_right, G.regular_apply,
      ← Point.inv_eval, extremalCoeff_eval, mul_inv_rev, hn_inv]
  have hy_minor : F.Minor (-d.w₀ lam) y := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← G.regular_one, G.regular_apply, hy_eval, inv_one, mul_one, inv_mul_cancel,
        Point.one_eval, Algebra.algebraMap_self_apply]
      exact (principalMinor_spec red F d lam hlam).norm
    · intro u hu
      have huM : r.n⁻¹ * u * r.n ∈ F.Uminus := by
        refine ⟨(hform.opposite u).mp hu.1, ?_⟩
        obtain ⟨m, hm⟩ := hu.2
        refine ⟨m, ?_⟩
        have hcp : ∀ k : ℕ, (r.n⁻¹ * u * r.n) ^ k = r.n⁻¹ * u ^ k * r.n := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, pow_succ, ih]; group
        rw [hcp, hm, mul_one, inv_mul_cancel]
      apply G.separating_of_smooth red.smooth
      intro g
      rw [← G.regular_apply, G.regular_left, G.regular_apply, hy_eval, hy_eval, mul_inv_rev,
        inv_inv, show r.n⁻¹ * (g⁻¹ * u) * r.n = (r.n⁻¹ * g⁻¹ * r.n) * (r.n⁻¹ * u * r.n) by group]
      have h1 := congrArg (fun a : A => (r.n⁻¹ * g⁻¹ * r.n).eval a)
        ((principalMinor_spec red F d lam hlam).lower _ huM)
      rwa [← G.regular_apply, G.regular_right, G.regular_apply] at h1
    · intro s
      obtain ⟨s', hs', hch⟩ := hform.representative s
      apply G.separating_of_smooth red.smooth
      intro g
      rw [← G.regular_apply, G.regular_right, G.regular_apply, map_smul, smul_eq_mul,
        hy_eval, hy_eval, mul_inv_rev,
        show r.n⁻¹ * ((F.T.τ s)⁻¹ * g⁻¹) * r.n =
          (r.n⁻¹ * F.T.τ s * r.n)⁻¹ * (r.n⁻¹ * g⁻¹ * r.n) by group, hs']
      have h1 := congrArg (fun a : A => (r.n⁻¹ * g⁻¹ * r.n).eval a)
        (principalMinor_left_torus red F d hlam s')
      rw [← G.regular_apply, G.regular_left, G.regular_apply, map_smul, smul_eq_mul] at h1
      rw [h1, neg_neg, show character (d.w₀ lam) s = character lam s' from hch lam]
    · intro v hv
      have hvU : r.n⁻¹ * v⁻¹ * r.n ∈ F.U := by
        refine ⟨(hform.opposite (r.n⁻¹ * v⁻¹ * r.n)).mpr ?_, ?_⟩
        · have hre : r.n⁻¹ * (r.n⁻¹ * v⁻¹ * r.n) * r.n = v⁻¹ := by
            rw [hn_inv]
            calc
              r.n * (r.n * v⁻¹ * r.n) * r.n = (r.n * r.n) * v⁻¹ * (r.n * r.n) := by group
              _ = v⁻¹ := by rw [hn_sq, one_mul, mul_one]
          rw [hre]
          exact F.minus.inv_mem hv.1
        · obtain ⟨m, hm⟩ := (unipotents_inv hv).2
          refine ⟨m, ?_⟩
          have hcp : ∀ k : ℕ, (r.n⁻¹ * v⁻¹ * r.n) ^ k = r.n⁻¹ * (v⁻¹) ^ k * r.n := fun k => by
            induction k with
            | zero => simp
            | succ k ih => rw [pow_succ, pow_succ, ih]; group
          rw [hcp, hm, mul_one, inv_mul_cancel]
      apply G.separating_of_smooth red.smooth
      intro g
      rw [← G.regular_apply, G.regular_right, G.regular_apply, hy_eval, hy_eval, mul_inv_rev,
        show r.n⁻¹ * (v⁻¹ * g⁻¹) * r.n = (r.n⁻¹ * v⁻¹ * r.n) * (r.n⁻¹ * g⁻¹ * r.n) by group]
      have h1 := congrArg (fun a : A => (r.n⁻¹ * g⁻¹ * r.n).eval a)
        ((principalMinor_spec red F d lam hlam).upper _ (unipotents_inv hvU))
      rw [← G.regular_apply, G.regular_left, inv_inv, G.regular_apply] at h1
      exact h1
  have hy_eq : y = principalMinor red F d (-d.w₀ lam) (dominant_star red F d hlam) :=
    minor_unique red F d hy_minor (principalMinor_spec red F d (-d.w₀ lam) (dominant_star red F d hlam))
  have hfin : G.σ (extremalCoeff red F d r lam hlam) = G.regularR r.n y := by
    rw [show y = G.regularR r.n (G.σ (extremalCoeff red F d r lam hlam)) from rfl,
      ← mul_apply_eq_comp, ← map_mul, hn_sq, map_one, one_apply_eq_self]
  rw [hfin, hy_eq, extremalCoeff]

/-- Rank-one Gauss evaluation along the cascade curve: `a_lam(x(t)) = t^{d(lam)}` for all `t : K`. -/
theorem extremalCoeff_at_lower {lam : F.P} (hlam : d.Dominant lam) :
    ∀ t : K, (r.lower t).eval (extremalCoeff red F d r lam hlam) = t ^ (d.degree lam).toNat := by
  let := red.domain
  obtain ⟨rank, _⟩ := root_structure K G red F d
  obtain ⟨p, hs, he⟩ := r.extend red
  let strong := hs.support.strong p
  obtain ⟨hn_eq, hl_eq, _⟩ := r.realizes he
  obtain ⟨hinv, _, _, _⟩ := r.manuscript red
  have hform := r.formulas red
  have hn_sq : r.n * r.n = 1 := by simpa [sq] using hinv
  have hdeg_nn : 0 ≤ d.degree lam := degree_nonneg_of_dominant hlam
  have hfam_eval (t : K) (a : A) :
      ((p.curve strong).family a).eval t = (r.lower t).eval a := by
    change ((p.curve strong).specialize t).eval a = (r.lower t).eval a
    rw [p.curve_at, hl_eq]
  have hat_one : (r.lower 1).eval (extremalCoeff red F d r lam hlam) = 1 := by
    rw [← hl_eq 1, strong.gauss, hn_eq, extremalCoeff_eval]
    have hu1 : p.upperProduct 1 ∈ F.U := strong.upper_mem 1
    have hu1_conj : r.n⁻¹ * p.upperProduct 1 * r.n ∈ F.Uminus := by
      refine ⟨(hform.opposite _).mp hu1.1, ?_⟩
      obtain ⟨m, hm⟩ := hu1.2
      refine ⟨m, ?_⟩
      have hcp : ∀ k : ℕ, (r.n⁻¹ * p.upperProduct 1 * r.n) ^ k =
          r.n⁻¹ * (p.upperProduct 1) ^ k * r.n := fun k => by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, ih]; group
      rw [hcp, hm, mul_one, inv_mul_cancel]
    have hre : p.upperProduct 1 * r.n * p.upperProduct 1 * r.n =
        p.upperProduct 1 * F.T.τ 1 * (r.n⁻¹ * p.upperProduct 1 * r.n) := by
      rw [map_one, mul_one]
      have hn_inv : r.n⁻¹ = r.n := inv_eq_of_mul_eq_one_right hn_sq
      rw [hn_inv]; group
    rw [hre, (principalMinor_spec red F d lam hlam).at_product hu1 1 hu1_conj,
      character_one, Units.val_one]
  have hpoly : (p.curve strong).family (extremalCoeff red F d r lam hlam) =
      Polynomial.X ^ (d.degree lam).toNat := by
    apply sub_eq_zero.mp
    apply poly_units_ext
    intro z
    rw [eval_sub, eval_pow, eval_X, eval_zero]
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : K) (by decide : 0 < 2)
    have hwn : w ≠ 0 := fun h0 => z.ne_zero (by rw [← hw, h0, zero_pow (by decide : 2 ≠ 0)])
    let wu : Kˣ := Units.mk0 w hwn
    have hwu_sq : wu ^ 2 = z := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hw)
    have hdil := strong.dilates (hs.lattice rank.central) (w0_involutive red F d) wu 1
    rw [p.curve_at, p.curve_at, hl_eq, hl_eq, mul_one,
      show (wu : K) ^ 2 = (z : K) from hw] at hdil
    rw [hfam_eval, ← hdil]
    have hconj := congrArg (fun a : A => (r.lower 1).eval a)
      (extremalCoeff_conjugation_torus red F d r hlam (cocharacter d.η wu))
    rw [G.conjugation_act, ← Hom.point_eval, conjugate_at, map_smul, smul_eq_mul,
      hat_one, mul_one] at hconj
    rw [hconj, character_pair, add_pair, show Lattice.pair lam d.η = d.degree lam from rfl,
      show Lattice.pair (-d.w₀ lam) d.η = d.degree (-d.w₀ lam) from rfl,
      degree_star red F d lam, ← two_mul, zpow_mul,
      show (wu : Kˣ) ^ (2 : ℤ) = z by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]; exact hwu_sq]
    have hzpow : (z ^ d.degree lam : Kˣ) = z ^ (d.degree lam).toNat := by
      conv_lhs => rw [← Int.toNat_of_nonneg hdeg_nn]
      exact zpow_natCast z _
    rw [hzpow, Units.val_pow_eq_pow_val, sub_self]
  intro t
  have h1 := congrArg (Polynomial.eval t) hpoly
  rw [eval_pow, eval_X, hfam_eval] at h1
  exact h1

/-- Every tangent vector in `G.lie` is the velocity of a rational curve through `1`. -/
private theorem lie_hasVelocity (red : G.Reductive) (F : G.Flag) (d : F.Data) (v : G.lie) :
    ∃ f : K → G.Point K, HasVelocity f v := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let p := rank.rootGroups hr
  have hs := rank.spaces hr
  let S : AddSubmonoid G.lie :=
    { carrier := {w | ∃ f, HasVelocity f w}
      zero_mem' := ⟨_, HasVelocity.one G⟩
      add_mem' := fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ => ⟨_, hf₁.mul hf₂⟩ }
  suffices hmem : v ∈ S from hmem
  obtain ⟨T, w, hw, hsum⟩ := F.T.ad_expansion v
  rw [← hsum]
  refine S.sum_mem fun i hi => ?_
  by_cases hi0 : i = 0
  · subst hi0
    exact ⟨_, F.T.line_velocity (rank.central _ (hw 0 hi).1)⟩
  · rcases hs.support i hi0 (w i) (hw i hi).2 (hw i hi).1 with hpos | hneg
    · obtain ⟨c, hc⟩ := hs.plus i hpos (w i) (hw i hi).1
      rw [hc]
      exact ⟨_, HasVelocity.parameter (p.root i hpos).plus c⟩
    · obtain ⟨c, hc⟩ := hs.minus (-i) hneg (w i) (by rw [neg_neg]; exact (hw i hi).1)
      rw [hc]
      exact ⟨_, HasVelocity.parameter (p.root (-i) hneg).minus c⟩

/-- The initial form of `a_lam` at ANY order `q` lies in `Q_B F`. -/
private theorem extremalCoeff_initial_mem_Q_B {lam : F.P} (hlam : d.Dominant lam) {q : ℕ}
    (ha : extremalCoeff red F d r lam hlam ∈ G.m ^ q) :
    G.initial red.smooth (extremalCoeff red F d r lam hlam) ha ∈ Q_B F := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let p := rank.rootGroups hr
  have hs := rank.spaces hr
  let xlam := principalMinor red F d lam hlam
  let alam := extremalCoeff red F d r lam hlam
  let clam : A := (conjugate r.n).pull xlam
  have hclam_eps : G.ε clam = 1 := by
    rw [show clam = _ from rfl, Hom.counit]
    exact (principalMinor_spec red F d lam hlam).norm
  have hprod_law (g : G.Point K) {b : G.Point K} (hb : b ∈ F.productPlus) :
      (g * b).eval alam = g.eval alam * b.eval clam := by
    obtain ⟨_, ⟨s, rfl⟩, u, hu, rfl⟩ := hb
    have h1 := congrArg (fun a : A => (g * F.T.τ s).eval a)
      (extremalCoeff_right_upper red F d r hlam hu)
    rw [← G.regular_apply, G.regular_right, G.regular_apply] at h1
    have h2 := congrArg (fun a : A => g.eval a) (extremalCoeff_right_torus red F d r hlam s)
    rw [← G.regular_apply, G.regular_right, G.regular_apply, map_smul, smul_eq_mul] at h2
    have h3 : (F.T.τ s * u).eval clam = (character (-d.w₀ lam) s : K) := by
      have hform := r.formulas red
      obtain ⟨s', hs', hch⟩ := hform.representative s
      have huM : r.n⁻¹ * u * r.n ∈ F.Uminus := by
        refine ⟨(hform.opposite u).mp hu.1, ?_⟩
        obtain ⟨m, hm⟩ := hu.2
        refine ⟨m, ?_⟩
        have hcp : ∀ k : ℕ, (r.n⁻¹ * u * r.n) ^ k = r.n⁻¹ * u ^ k * r.n := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, pow_succ, ih]; group
        rw [hcp, hm, mul_one, inv_mul_cancel]
      rw [show clam = (conjugate r.n).pull xlam from rfl, ← Hom.point_eval, conjugate_at,
        show r.n⁻¹ * (F.T.τ s * u) * r.n =
          1 * (r.n⁻¹ * F.T.τ s * r.n) * (r.n⁻¹ * u * r.n) by group,
        hs', (principalMinor_spec red F d lam hlam).at_product (unipotents_one F.plus) s' huM,
        character_neg, character_neg, show character (d.w₀ lam) s = character lam s' from hch lam]
    rw [← mul_assoc, h1, h2, h3, mul_comm]
  obtain ⟨P, hP_eq, hP_lead⟩ := HasVelocity.symbol ha
  have hP_init : P = G.initial red.smooth alam ha := by
    apply (G.fromPolynomial_bijective red.smooth).1
    unfold AffineGroup.initial
    rw [hP_eq, G.fromPolynomial_adicIso]
  rw [← hP_init]
  intro v w hw
  obtain ⟨fv, hfv⟩ := lie_hasVelocity red F d v
  obtain ⟨fw, hfw, hfw_mem⟩ := (hs.product_directions rank.central).2 w hw
  have hlead1 : RationalPath.Leading q (fun t => (fv t * fw t).eval alam)
      (G.model.atVector (v + w) P) :=
    hP_lead (fun t => fv t * fw t) (v + w) (hfv.mul hfw)
  have hlead2 : RationalPath.Leading q (fun t => (fv t * fw t).eval alam)
      (G.model.atVector v P) := by
    have hfun : (fun t => (fv t * fw t).eval alam) = (fun t => (fv t).eval alam * (fw t).eval clam) :=
      funext fun t => hprod_law (fv t) (hfw_mem t)
    rw [hfun]
    have hfv_l := hP_lead fv v hfv
    have hfw_l : RationalPath.Leading 0 (fun t => (fw t).eval clam) 1 := by
      have := (hfw clam).leading
      rwa [hclam_eps] at this
    simpa only [add_zero, mul_one] using hfv_l.mul hfw_l
  apply sub_eq_zero.mp
  have hdiff : RationalPath.Leading q (fun _ : K => (0 : K))
      (G.model.atVector (v + w) P + -(G.model.atVector v P)) := by
    have hneg : RationalPath.Leading q (fun t => -((fv t * fw t).eval alam))
        (-(G.model.atVector v P)) := by
      simpa only [neg_one_mul, zero_add] using (RationalPath.Leading.constant (-1 : K)).mul hlead2
    simpa only [add_neg_cancel] using hlead1.add hneg
  rw [sub_eq_add_neg]
  exact hdiff.vanish (fun _ => rfl)

omit [IsAlgClosed K] in
private theorem initial_congr (s : G.Smooth) {p q : ℕ} {a b : A}
    (ha : a ∈ G.m ^ p) (hb : b ∈ G.m ^ q) (hpq : p = q) (hab : a = b) :
    G.initial s a ha = G.initial s b hb := by
  subst hpq; subst hab; rfl

omit [IsAlgClosed K] in
private theorem initial_smul (s : G.Smooth) {q : ℕ} (c : K) {a : A}
    (ha : a ∈ G.m ^ q) (hca : c • a ∈ G.m ^ q) :
    G.initial s (c • a) hca = c • G.initial s a ha := by
  have hc0 : algebraMap K A c ∈ G.m ^ 0 := by rw [pow_zero, Ideal.one_eq_top]; trivial
  have h1 := G.initial_mul s hc0 ha
  rw [G.initial_residue, AlgHom.commutes, Algebra.algebraMap_self_apply] at h1
  conv_rhs at h1 => rw [← Algebra.smul_def]
  exact (initial_congr s hca (mul_pow_mem hc0 ha) (zero_add q).symm (Algebra.smul_def c a)).trans h1

/-- **Exact ordinary order of `a_lam` at `1`** (Proposition 10.7, part 1):
`a_lam ∈ G.m ^ (d.degree lam).toNat` and `a_lam ∉ G.m ^ ((d.degree lam).toNat + 1)`. -/
theorem extremalCoeff_order {lam : F.P} (hlam : d.Dominant lam) :
    extremalCoeff red F d r lam hlam ∈ G.m ^ (d.degree lam).toNat ∧
      extremalCoeff red F d r lam hlam ∉ G.m ^ ((d.degree lam).toNat + 1) := by
  classical
  let := red.domain
  obtain ⟨p, hs, he⟩ := r.extend red
  let strong := hs.support.strong p
  obtain ⟨_, hl_eq, hX_eq⟩ := r.realizes he
  let alam := extremalCoeff red F d r lam hlam
  let deg := (d.degree lam).toNat
  have hfam : (p.curve strong).family alam = Polynomial.X ^ deg := by
    apply Polynomial.funext
    intro t
    rw [eval_pow, eval_X]
    change ((p.curve strong).specialize t).eval alam = t ^ deg
    rw [p.curve_at, hl_eq]
    exact extremalCoeff_at_lower red F d r hlam t
  have hnot_gt (q : ℕ) (hq : deg < q) : alam ∉ G.m ^ q := by
    intro hmem
    have hdeg_coeff : ((p.curve strong).family alam).coeff deg = 0 :=
      (Polynomial.X_pow_dvd_iff.mp (Curve.filtered (p.curve strong) q alam hmem)) deg hq
    rw [hfam, Polynomial.coeff_X_pow, ite_eq_left rfl] at hdeg_coeff
    exact one_ne_zero hdeg_coeff
  have hnot_succ : alam ∉ G.m ^ (deg + 1) := hnot_gt (deg + 1) (Nat.lt_succ_self _)
  have hex : ∃ q : ℕ, alam ∉ G.m ^ q := ⟨deg + 1, hnot_succ⟩
  let q₁ := Nat.find hex
  have hq₁_not : alam ∉ G.m ^ q₁ := Nat.find_spec hex
  have hq₁_pos : 0 < q₁ := by
    by_contra h0
    have hq0 : q₁ = 0 := by omega
    rw [hq0, pow_zero, Ideal.one_eq_top] at hq₁_not
    exact hq₁_not Submodule.mem_top
  let q₀ := q₁ - 1
  have hq₀_mem : alam ∈ G.m ^ q₀ := by
    by_contra hnot
    exact Nat.find_min hex (show q₀ < Nat.find hex by omega) hnot
  have hq₀_not : alam ∉ G.m ^ (q₀ + 1) := by
    rwa [show q₀ + 1 = q₁ by omega]
  let P₀ : G.Q := G.initial red.smooth alam hq₀_mem
  have hP₀_ne : P₀ ≠ 0 := fun h0 => hq₀_not ((G.initial_zero_iff red.smooth hq₀_mem).mp h0)
  have hP₀_QB : P₀ ∈ Q_B F := extremalCoeff_initial_mem_Q_B red F d r hlam hq₀_mem
  have hP₀_U (u : G.Point K) (hu : u ∈ F.U) : G.adjoint.act u P₀ = P₀ := by
    obtain ⟨hb, hact⟩ := G.initial_action red.smooth hq₀_mem (G.pointDual u)
    have hact' : G.adjoint.act u P₀ = G.initial red.smooth (G.conjugation.rep.action (G.pointDual u) alam) hb := by
      rw [G.adjoint.act_apply]; exact hact.symm
    rw [hact']
    exact initial_congr red.smooth hb hq₀_mem rfl
      ((G.conjugation.act_apply u alam).symm.trans (extremalCoeff_conjugation_upper red F d r hlam hu))
  have hP₀_T (t : TorusPoints K F.rank) :
      G.adjoint.act (F.T.τ t) P₀ = (character (lam + (-d.w₀ lam)) t : K) • P₀ := by
    obtain ⟨hb, hact⟩ := G.initial_action red.smooth hq₀_mem (G.pointDual (F.T.τ t))
    have hact' : G.adjoint.act (F.T.τ t) P₀ =
        G.initial red.smooth (G.conjugation.rep.action (G.pointDual (F.T.τ t)) alam) hb := by
      rw [G.adjoint.act_apply]; exact hact.symm
    rw [hact']
    have hsm_mem : (character (lam + (-d.w₀ lam)) t : K) • alam ∈ G.m ^ q₀ := by
      rw [Algebra.smul_def]
      exact (G.m ^ q₀).mul_mem_left _ hq₀_mem
    rw [← initial_smul red.smooth (character (lam + (-d.w₀ lam)) t : K) hq₀_mem hsm_mem]
    exact initial_congr red.smooth hb hsm_mem rfl
      ((G.conjugation.act_apply (F.T.τ t) alam).symm.trans
        (extremalCoeff_conjugation_torus red F d r hlam t))
  have hP₀_X_ne : G.model.atVector r.X P₀ ≠ 0 := by
    intro h0
    apply hP₀_ne
    have hE : d.NegativeVectors r.E := (r.formulas red).nonzero
    refine borel_orbit_dense_Vminus red F d hE hP₀_QB fun b hb => ?_
    rw [(d.halves red).1, F.T.half_mem] at hb
    obtain ⟨_, ⟨t, rfl⟩, u, hu, rfl⟩ := hb
    have huU : u ∈ F.U := ⟨(d.halves red).1.symm ▸ F.T.rising_half d.twiceRho hu,
      F.T.rising_unipotent hu⟩
    have hact_b : G.adjoint.act (F.T.τ t * u)⁻¹ P₀ =
        (character (lam + (-d.w₀ lam)) t⁻¹ : K) • P₀ := by
      rw [mul_inv_rev, G.adjoint.act_mul, AlgHom.comp_apply, ← map_inv, hP₀_T t⁻¹,
        map_smul, hP₀_U u⁻¹ (unipotents_inv huU)]
    have hev : G.model.atVector (localAd (F.T.τ t * u) r.X) P₀ =
        G.model.atVector r.X (G.adjoint.act (F.T.τ t * u)⁻¹ P₀) := by
      rw [atVector_adjoint_act, inv_inv]
    change G.model.atVector (localAd (F.T.τ t * u) r.X) P₀ = 0
    rw [hev, hact_b, map_smul, h0, smul_zero]
  have hcoeff_q₀ : ((p.curve strong).family alam).coeff q₀ = G.model.atVector r.X P₀ := by
    have h1 := (p.curve strong).velocity_term hq₀_mem
    have h2 : (p.curve strong).derivative P₀ = ((p.curve strong).family alam).coeff q₀ := by
      rw [Arc.derivative, AlgHom.comp_apply, show P₀ = G.initial red.smooth alam hq₀_mem from rfl]
      unfold AffineGroup.initial
      rw [G.fromPolynomial_adicIso]
      exact h1
    have h3 : (p.curve strong).derivative = G.model.atVector r.X := by
      rw [(p.curve strong).derivative_atVector]
      change G.model.atVector (p.curve strong).tangent = G.model.atVector (∑ i, r.E i)
      rw [hX_eq strong]
    rw [← h2, h3]
  have hq₀_eq : q₀ = deg := by
    by_contra hne
    rw [hfam, Polynomial.coeff_X_pow, ite_eq_right hne] at hcoeff_q₀
    exact hP₀_X_ne hcoeff_q₀.symm
  change alam ∈ G.m ^ deg ∧ alam ∉ G.m ^ (deg + 1)
  exact ⟨hq₀_eq ▸ hq₀_mem, hnot_succ⟩

/-- The initial form `p_lam := in_{d(lam)}(a_lam) ∈ G.Q` of the extremal matrix coefficient `a_lam`. -/
def initialForm {lam : F.P} (hlam : d.Dominant lam) : G.Q :=
  G.initial red.smooth (extremalCoeff red F d r lam hlam) (extremalCoeff_order red F d r hlam).1

theorem initialForm_mem_Q_B {lam : F.P} (hlam : d.Dominant lam) :
    initialForm red F d r hlam ∈ Q_B F :=
  extremalCoeff_initial_mem_Q_B red F d r hlam (extremalCoeff_order red F d r hlam).1

theorem initialForm_homogeneous {lam : F.P} (hlam : d.Dominant lam) :
    (initialForm red F d r hlam).IsHomogeneous (d.degree lam).toNat :=
  G.initial_homogeneous red.smooth (extremalCoeff_order red F d r hlam).1

theorem initialForm_upperFixed {lam : F.P} (hlam : d.Dominant lam) :
    initialForm red F d r hlam ∈ G.adjoint.upperFixed F := by
  intro u hu
  have hmem := (extremalCoeff_order red F d r hlam).1
  obtain ⟨hb, hact⟩ := G.initial_action red.smooth hmem (G.pointDual u)
  have hact' : G.adjoint.act u (initialForm red F d r hlam) =
      G.initial red.smooth (G.conjugation.rep.action (G.pointDual u) (extremalCoeff red F d r lam hlam)) hb := by
    rw [G.adjoint.act_apply]; exact hact.symm
  rw [hact']
  exact initial_congr red.smooth hb hmem rfl
    ((G.conjugation.act_apply u _).symm.trans (extremalCoeff_conjugation_upper red F d r hlam hu))

theorem initialForm_torus_weight {lam : F.P} (hlam : d.Dominant lam) (t : TorusPoints K F.rank) :
    G.adjoint.act (F.T.τ t) (initialForm red F d r hlam) =
      (character (lam + (-d.w₀ lam)) t : K) • initialForm red F d r hlam := by
  have hmem := (extremalCoeff_order red F d r hlam).1
  obtain ⟨hb, hact⟩ := G.initial_action red.smooth hmem (G.pointDual (F.T.τ t))
  have hact' : G.adjoint.act (F.T.τ t) (initialForm red F d r hlam) =
      G.initial red.smooth (G.conjugation.rep.action (G.pointDual (F.T.τ t))
        (extremalCoeff red F d r lam hlam)) hb := by
    rw [G.adjoint.act_apply]; exact hact.symm
  rw [hact']
  have hsm_mem : (character (lam + (-d.w₀ lam)) t : K) • extremalCoeff red F d r lam hlam ∈
      G.m ^ (d.degree lam).toNat := by
    rw [Algebra.smul_def]
    exact (G.m ^ (d.degree lam).toNat).mul_mem_left _ hmem
  rw [initialForm, ← initial_smul red.smooth (character (lam + (-d.w₀ lam)) t : K) hmem hsm_mem]
  exact initial_congr red.smooth hb hsm_mem rfl
    ((G.conjugation.act_apply (F.T.τ t) _).symm.trans
      (extremalCoeff_conjugation_torus red F d r hlam t))

theorem initialForm_at_X {lam : F.P} (hlam : d.Dominant lam) :
    G.model.atVector r.X (initialForm red F d r hlam) = 1 := by
  let := red.domain
  obtain ⟨p, hs, he⟩ := r.extend red
  let strong := hs.support.strong p
  obtain ⟨_, hl_eq, hX_eq⟩ := r.realizes he
  have hmem := (extremalCoeff_order red F d r hlam).1
  have hfam : (p.curve strong).family (extremalCoeff red F d r lam hlam) =
      Polynomial.X ^ (d.degree lam).toNat := by
    apply Polynomial.funext
    intro t
    rw [eval_pow, eval_X]
    change ((p.curve strong).specialize t).eval (extremalCoeff red F d r lam hlam) = _
    rw [p.curve_at, hl_eq]
    exact extremalCoeff_at_lower red F d r hlam t
  have h1 := (p.curve strong).velocity_term hmem
  have h2 : (p.curve strong).derivative (initialForm red F d r hlam) =
      ((p.curve strong).family (extremalCoeff red F d r lam hlam)).coeff (d.degree lam).toNat := by
    rw [Arc.derivative, AlgHom.comp_apply, initialForm]
    unfold AffineGroup.initial
    rw [G.fromPolynomial_adicIso]
    exact h1
  have h3 : (p.curve strong).derivative = G.model.atVector r.X := by
    rw [(p.curve strong).derivative_atVector]
    change G.model.atVector (p.curve strong).tangent = G.model.atVector (∑ i, r.E i)
    rw [hX_eq strong]
  rw [← h3, h2, hfam, Polynomial.coeff_X_pow, ite_eq_left rfl]

theorem initialForm_zero : initialForm red F d r (dominant_zero d) = 1 := by
  have h1 : initialForm red F d r (dominant_zero d) =
      G.initial red.smooth (1 : A) (by rw [pow_zero, Ideal.one_eq_top]; trivial) :=
    initial_congr red.smooth _ _ (by simp) (extremalCoeff_zero red F d r)
  rw [h1, G.initial_residue, map_one, map_one]

theorem initialForm_mul {lam μ : F.P} (hlam : d.Dominant lam) (hμ : d.Dominant μ) :
    initialForm red F d r hlam * initialForm red F d r hμ =
      initialForm red F d r (dominant_add hlam hμ) := by
  have hmemlam := (extremalCoeff_order red F d r hlam).1
  have hmemμ := (extremalCoeff_order red F d r hμ).1
  have hdeg : (d.degree lam).toNat + (d.degree μ).toNat = (d.degree (lam + μ)).toNat := by
    have h1 := degree_nonneg_of_dominant hlam
    have h2 := degree_nonneg_of_dominant hμ
    rw [d.degree_add]
    omega
  unfold initialForm
  rw [← G.initial_mul red.smooth hmemlam hmemμ]
  exact initial_congr red.smooth _ _ hdeg (extremalCoeff_mul red F d r hlam hμ)

/-- If `lam ∈ d.Λ` (`lam ∈ d.Γ ∧ d.Dominant lam`), then `G.σ a_lam = a_lam` and `p_lam` is a cycle! -/
theorem extremalCoeff_fixed_of_Γ {lam : F.P} (hlamΓ : lam ∈ d.Γ) (hlam : d.Dominant lam) :
    G.σ (extremalCoeff red F d r lam hlam) = extremalCoeff red F d r lam hlam := by
  rw [extremalCoeff_inv red F d r hlam]
  have heq : -d.w₀ lam = lam := ((d.mem_Γ lam).mp hlamΓ).symm
  congr 1

theorem initialForm_cycle_of_Γ {lam : F.P} (hlamΓ : lam ∈ d.Γ) (hlam : d.Dominant lam) :
    G.polyD.d (initialForm red F d r hlam) = 0 := by
  let := G.coordinate_char
  have hmem := (extremalCoeff_order red F d r hlam).1
  rw [initialForm, G.inversion_d red.smooth hmem]
  exact (G.initial_zero_iff red.smooth (G.inversion_raises hmem)).mpr (by
    rw [transfer_apply]
    change extremalCoeff red F d r lam hlam + G.σ (extremalCoeff red F d r lam hlam) ∈ _
    rw [extremalCoeff_fixed_of_Γ red F d r hlamΓ hlam, CharTwo.add_self_eq_zero]
    exact Ideal.zero_mem _)

end ExtremalCoefficients

end
end CharTwo.Highest
