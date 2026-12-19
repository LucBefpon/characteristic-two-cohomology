import CharTwo.MinorReduction
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Adjoint blocks attached to the faces of the chamber

Order the adjoint representation by the scalar product of its weights
with a dominant character. Negative weight spaces form the desired
block. Lower parameters preserve this subspace and upper parameters
preserve its complement. Thus the block of the product factors for
multiplication on the appropriate side.
-/
namespace CharTwo.AffineGroup.Flag.Data.RootGroups.RootSpaces
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [Infinite K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {p : d.RootGroups} (h : p.RootSpaces) (i : d.Λ)

namespace Block

abbrev Index (i : d.Λ) := ↥(d.radicalRoots i.val)

variable {i}

def vec (p : d.RootGroups) (j : Index i) : G.lie :=
  (p.root j.val (d.radical_subset _ j.property)).minus.vector

omit [Algebra.FiniteType K A] in
theorem weight (p : d.RootGroups) (j : Index i) : F.T.Weight (-j.val) (vec p j) :=
  (p.root _ _).minus.vector_weight

omit [Algebra.FiniteType K A] in
include h in
theorem ne (j : Index i) : vec p j ≠ 0 := by
  exact h.minus_nonzero (d.radical_subset _ j.property)

def coeff (j : Index i) : G.lie →ₗ[K] K :=
  (Module.Projective.exists_dual_eq_one K (ne h j)).choose.comp (d.weightProj (-j.val))

theorem coeff_same (j : Index i) : coeff h j (vec p j) = 1 := by
  rw [coeff,LinearMap.comp_apply,d.weightProj_same (weight p j)]
  exact (Module.Projective.exists_dual_eq_one K (ne h j)).choose_spec

variable {b : F.P} {x : G.lie}

theorem coeff_ne (j : Index i) (hb : -j.val ≠ b) (hx : F.T.Weight b x) :
    coeff h j x = 0 := by
  rw [coeff,LinearMap.comp_apply,d.weightProj_other hb hx,map_zero]

theorem delta (j k : Index i) : coeff h j (vec p k) = if j = k then 1 else 0 := by
  split
  · next he => subst k; exact coeff_same h j
  · next hn => exact coeff_ne h _ (fun he => hn (Subtype.ext (neg_injective he))) (weight p k)

variable (i)

def proj : G.lie →ₗ[K] G.lie :=
  ∑ j : Index i, (coeff h j).smulRight (vec p j)

theorem proj_apply (x : G.lie) :
    proj h i x = ∑ j : Index i, coeff h j x • vec p j := by
  simp only [proj,LinearMap.sum_apply,LinearMap.smulRight_apply]

theorem proj_vec (j : Index i) : proj h i (vec p j) = vec p j := by
  simp [proj_apply,delta]

theorem proj_neg (hx : F.T.Weight b x) (hb : d.metric b i.val < 0) : proj h i x = x := by
  by_cases hz : x = 0
  · rw [hz,map_zero]
  have hn : b ≠ 0 := fun he => by rw [he,d.metric_zero] at hb; exact lt_irrefl _ hb
  have hr := (h.support _ hn _ hz hx).resolve_left
    (fun hm => (not_lt_of_ge (d.metric_of_dominant i.property.2 hm)) hb)
  have ht : -b ∈ d.radicalRoots i.val := Finset.mem_filter.mpr
    ⟨hr,by rw [d.metric_neg]; exact neg_pos.mpr hb⟩
  obtain ⟨u,hu⟩ := h.minus _ hr x (by rw [neg_neg]; exact hx)
  rw [hu,map_smul]
  exact congrArg (u • ·) (proj_vec h i ⟨-b,ht⟩)

theorem coeff_nonneg (hx : F.T.Weight b x) (hb : 0 ≤ d.metric b i.val) (j : Index i) :
    coeff h j x = 0 := by
  apply coeff_ne h j _ hx
  intro he
  rw [← he,d.metric_neg] at hb
  exact (not_le_of_gt (d.radical_metric j.property)) (neg_nonneg.mp hb)

theorem proj_nonneg (hx : F.T.Weight b x) (hb : 0 ≤ d.metric b i.val) :
    proj h i x = 0 := by
  rw [proj_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [coeff_nonneg h i hx hb,zero_smul]

theorem proj_upper {a : F.P} (ha : a ∈ d.roots) (t : K) (x : G.lie) (j : Index i) :
    coeff h j (localAd ((p.root a ha).plus.u t) (proj h i x)) =
      coeff h j (localAd ((p.root a ha).plus.u t) x) := by
  obtain ⟨S,v,hv,he⟩ := F.T.ad_expansion x
  rw [← he,map_sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rcases lt_or_ge (d.metric b i.val) 0 with hn|hn
  · rw [proj_neg h i (hv b hb).1 hn]
  rw [proj_nonneg h i (hv b hb).1 hn,map_zero,map_zero]
  obtain ⟨N,_,he'⟩ := (p.root a ha).plus.expansion (v b)
  rw [he',map_sum]
  symm
  apply Finset.sum_eq_zero
  intro n _
  have ht := (p.root a ha).plus.term_weight (hv b hb).1 n
  rw [map_smul,coeff_nonneg h i ht _,smul_zero]
  rw [d.metric_add,d.metric_smul]
  exact add_nonneg hn (mul_nonneg (by omega) (d.metric_of_dominant i.property.2 ha))

theorem proj_lower {a : F.P} (ha : a ∈ d.roots) (t : K) (j : Index i) :
    proj h i (localAd ((p.root a ha).minus.u t) (vec p j)) =
      localAd ((p.root a ha).minus.u t) (vec p j) := by
  obtain ⟨N,_,he⟩ := (p.root a ha).minus.expansion (vec p j)
  rw [he,map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_smul,proj_neg h i ((p.root a ha).minus.term_weight (weight p j) n) _]
  rw [d.metric_add,d.metric_smul,d.metric_neg,d.metric_neg]
  exact add_neg_of_neg_of_nonpos (neg_neg_of_pos (d.radical_metric j.property))
    (mul_nonpos_of_nonneg_of_nonpos (by omega)
      (neg_nonpos.mpr (d.metric_of_dominant i.property.2 ha)))


def matrix (g : G.Point K) : Matrix (Index i) (Index i) K :=
  Matrix.of fun j k => coeff h j (localAd g (vec p k))

theorem matrix_one : matrix h i 1 = 1 := by
  ext j k
  simp only [matrix,Matrix.of_apply,localAd_one,delta,Matrix.one_apply]

theorem matrix_mul (g u : G.Point K) (j k : Index i) :
    (matrix h i g * matrix h i u) j k =
      coeff h j (localAd g (proj h i (localAd u (vec p k)))) := by
  simp only [Matrix.mul_apply,matrix,Matrix.of_apply,proj_apply,map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem matrix_upper (g : G.Point K) {a : F.P} (ha : a ∈ d.roots) (t : K) :
    matrix h i ((p.root a ha).plus.u t * g) =
      matrix h i ((p.root a ha).plus.u t) * matrix h i g := by
  ext j k
  rw [matrix_mul,proj_upper]
  exact congrArg (coeff h j) (localAd_mul _ _ _)

theorem matrix_lower (g : G.Point K) {a : F.P} (ha : a ∈ d.roots) (t : K) :
    matrix h i (g * (p.root a ha).minus.u t) =
      matrix h i g * matrix h i ((p.root a ha).minus.u t) := by
  ext j k
  rw [matrix_mul,proj_lower]
  exact congrArg (coeff h j) (localAd_mul _ _ _)

theorem det_one {a : F.P} (r : F.Parameter a) (t : K)
    (he : matrix h i (r.u t * r.u t) = matrix h i (r.u t) * matrix h i (r.u t)) :
    (matrix h i (r.u t)).det = 1 := by
  have he' := congrArg Matrix.det he.symm
  rw [Matrix.det_mul,← sq,show r.u t * r.u t = 1 from
    (congrArg (· * r.u t) (r.involution t).symm).trans (inv_mul_cancel _),
    matrix_one,Matrix.det_one] at he'
  apply frobenius_inj K 2
  rw [frobenius_def,map_one,he']

theorem det_upper {u : G.Point K} (hu : u ∈ F.U) (g : G.Point K) :
    (matrix h i (u * g)).det = (matrix h i g).det := by
  have hm := p.upper hu
  clear hu
  induction hm using Submonoid.closure_induction generalizing g with
  | mem x hx =>
    obtain ⟨a,ha,t,rfl⟩ := hx
    rw [matrix_upper,Matrix.det_mul,det_one h i _ t (matrix_upper h i _ ha t),one_mul]
  | one => rw [one_mul]
  | mul x y _ _ hx hy => rw [mul_assoc,hx,hy]

theorem det_lower {u : G.Point K} (hu : u ∈ F.Uminus) (g : G.Point K) :
    (matrix h i (g * u)).det = (matrix h i g).det := by
  have hm := p.lower hu
  clear hu
  induction hm using Submonoid.closure_induction generalizing g with
  | mem x hx =>
    obtain ⟨a,ha,t,rfl⟩ := hx
    rw [matrix_lower,Matrix.det_mul,det_one h i _ t (matrix_lower h i _ ha t),mul_one]
  | one => rw [mul_one]
  | mul x y _ _ hx hy => rw [← mul_assoc,hy,hx]

theorem det_torus (g : G.Point K) (t : TorusPoints K F.rank) :
    (matrix h i (g * F.T.τ t)).det =
      (character (-d.determinantWeight i.val) t : K) * (matrix h i g).det := by
  have hm : matrix h i (g * F.T.τ t) = matrix h i g *
      Matrix.diagonal (fun j : Index i => (character (-j.val) t : K)) := by
    ext j k
    rw [Matrix.mul_diagonal]
    simp only [matrix,Matrix.of_apply,localAd_mul,weight p k t,map_smul,smul_eq_mul,mul_comm]
  rw [hm,Matrix.det_mul,Matrix.det_diagonal,mul_comm]
  congr 1
  change ∏ j ∈ (d.radicalRoots i.val).attach, (character (-j.val) t : K) = _
  rw [Finset.prod_attach _ (fun j => (character (-j) t : K)),determinantWeight]
  induction d.radicalRoots i.val using Finset.induction_on with
  | empty => simp [character_zero]
  | @insert b s hb ih =>
    rw [Finset.prod_insert hb,Finset.sum_insert hb,ih,neg_add,character_add,Units.val_mul]

def form : A :=
  Matrix.det (Matrix.of (fun j k : Index i =>
    CharTwo.slice (coeff h j) (localOrbitTensor (vec p k))))

theorem eval (g : G.Point K) : G.regular (form h i) g = (matrix h i g).det := by
  change g.eval.toRingHom _ = _
  rw [form,RingHom.map_det]
  congr 1
  ext j k
  exact (slice_exchange (coeff h j) g.eval.toLinearMap (localOrbitTensor (vec p k))).symm.trans
    (congrArg (coeff h j) (localOrbitTensor_slice g (vec p k)))

end Block
end
end CharTwo.AffineGroup.Flag.Data.RootGroups.RootSpaces
