import EveCartierFrame

/-!
# Uniqueness for the normalized trace product

Only the *generators* of the Frobenius dual are compared by units. No
uniqueness property of B-canonical splittings is being used. Changing
the representative of the longest element introduces a torus scalar.
-/
noncomputable section
namespace EveCartier
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open PhaseTwo.Trace PhaseTwo.ManuscriptEmbedding PhaseTwo.Manuscript.PeterWeyl
open QuotAtlas
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 170000

variable {K A R : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem line_scalar {X : G.AlgebraAction R} (u : d.UpperIso X) (i : d.Λ)
    {a b : R} (ha : d.weights.Highest X.rep.onPoints i.val a)
    (hb : d.weights.Highest X.rep.onPoints i.val b) (ha₀ : a ≠ 0) (hb₀ : b ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ a = c • b := by
  have scalar {x : R} (h : d.weights.Highest X.rep.onPoints i.val x) (hn : x ≠ 0) :
      ∃ c : K, c ≠ 0 ∧ x = c • (u.monomial i 1).val := by
    let y : X.upperFixed F := ⟨x,fun g hg => (X.act_rep g _).symm.trans (h.2 g hg)⟩
    let c := (u.equiv y).coeff i
    have he : x = c • (u.monomial i 1).val :=
      ((d.split X.rep).proj_same h.1).symm.trans
        ((u.projected y i).trans (congrArg Subtype.val (u.monomial_smul i c).symm))
    exact ⟨c,fun hz => hn (he.trans (by rw [hz,zero_smul])),he⟩
  obtain ⟨c,hc,h⟩ := scalar ha ha₀
  obtain ⟨e,he,k⟩ := scalar hb hb₀
  exact ⟨c/e,div_ne_zero hc he,by rw [h,k,smul_smul,div_mul_cancel₀ _ he]⟩

theorem move_line (red : G.Reductive) (p q : d.RootGroups)
    {X : G.AlgebraAction R} {a : R} {μ : F.P}
    (h : d.weights.Highest X.rep.onPoints μ a) :
    ∃ c : K, c ≠ 0 ∧ X.act p.n a = c • X.act q.n a := by
  let := red.domain
  have rank := (root_structure K G red F d).1
  have hp := (spaces red p).longest rank.central
  have hq := (spaces red q).longest rank.central
  obtain ⟨t,ht⟩ := PhaseTwo.Rep.normalizer_compare red d hq.inv_equiv hp.inv_equiv
  rw [inv_inv] at ht
  have he : p.n = q.n * F.T.τ t := by rw [ht,mul_inv_cancel_left]
  have ht' : X.act (F.T.τ t) a = (character μ t : K) • a :=
    (X.act_rep _ _).symm.trans ((d.eig_iff _).mp h.1 t)
  exact ⟨_,(character μ t).ne_zero,by rw [he,X.act_mul,AlgHom.comp_apply,ht',map_smul]⟩

variable {p : d.RootGroups} {red : G.Reductive} {j : Untwist K G.T →ₐ[K] A}
    {C T : Untwist K G.T →+ Untwist K G.T} {v z : Untwist K G.T}

/-- Any square root of the extremal pair at any mark is a nonzero
scalar multiple of the frame multiplier. -/
theorem section_scalar (f : Frame p (G.tateUntwist red.smooth) j C v z)
    (q : d.RootGroups) {a w : Untwist K G.T} (ha : a ≠ 0)
    (hh : d.weights.Highest (G.tateUntwist red.smooth).rep.onPoints d.rootSum a)
    (hw : w ^ 2 = a * (G.tateUntwist red.smooth).act q.n a) :
    ∃ c : K, c ≠ 0 ∧ w = c • z := by
  let X := G.tateUntwist red.smooth
  let := red.domain
  let := G.coordinate_char
  obtain ⟨u⟩ := (d.schemeTheoremB red).original.tate_weights.upper
  let i : d.Λ := ⟨_,(sum_label red d).1⟩
  obtain ⟨c,hc,h⟩ := line_scalar u i hh (frame_highest (red := red) f) ha f.nonzero
  obtain ⟨e,he,k⟩ := move_line (X := X) red q p (frame_highest (red := red) f)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (c*(c*e)) (by decide : 0 < 2)
  have hb₀ : b ≠ 0 := fun hn => mul_ne_zero hc (mul_ne_zero hc he)
    (by rw [← hb,hn,zero_pow (by decide : 2 ≠ 0)])
  refine ⟨b,hb₀,f.chart.inj (frobenius_inj A 2 ?_)⟩
  rw [frobenius_def,frobenius_def,← map_pow,← map_pow,hw,smul_pow,hb,f.square,h,
    map_smul,k,smul_smul,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem high_square (red : G.Reductive) (q : d.RootGroups) (i : d.Λ) :
    high red q i ^ 2 = high red q (i+i) := by
  rw [sq]
  exact congrArg Subtype.val (coefficient_mul red ⟨q.member⟩ i i)

/-- The literal product f₊ · n f₊ of the paper. -/
def product (red : G.Reductive) (q : d.RootGroups) (i : d.Λ) : Untwist K G.T :=
  high red q i * (G.tateUntwist red.smooth).act q.n (high red q i)

theorem product_scalar (f : Frame p (G.tateUntwist red.smooth) j C v z)
    (q : d.RootGroups) (i : d.Λ) (hi : i.val + i.val = d.rootSum) :
    ∃ c : K, c ≠ 0 ∧ product red q i = c • z := by
  have ha := high_spec red q (i+i)
  refine section_scalar (red := red) f q ha.1 (by rw [← hi];exact ha.2) ?_
  rw [product,mul_pow,← map_pow,high_square]

/-- All units in the untwisted Tate ring are scalars. The scalar on
the underlying cup ring is the square of the untwisted one. -/
theorem tate_unit (red : G.Reductive) (a : Untwist K G.T) (ha : IsUnit a) :
    ∃ c : K, a = algebraMap K (Untwist K G.T) c := by
  let := ((CharTwo.theoremA K).at_group G red).cohomology_ring.domain
  let e := cupMap red
  obtain ⟨c,hc⟩ := cup_unit _ ((ha.map e).map (Untwist.of K G.H).symm)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  refine ⟨b,(cup_bijective red).injective ?_⟩
  rw [AlgHom.commutes,Untwist.algebraMap_eq,hb]
  exact ((Untwist.of K G.H).symm_apply_eq.mp hc)

/-- Replacing the dual generator and rescaling the multiplier changes
the trace product by one nonzero output scalar, computed at 1. -/
theorem normalize (f : Frame p (G.tateUntwist red.smooth) j C v z)
    (hT : Generator T) {w : Untwist K G.T} (hw : ∃ c : K, c ≠ 0 ∧ w = c • z) :
    ∃ b : K, b ≠ 0 ∧ T w = algebraMap K (Untwist K G.T) b ∧
      ∀ x, T (w*x) = b • sectionMap C z x := by
  obtain ⟨a,ha⟩ := f.dual.spans T hT.linear
  obtain ⟨a',ha'⟩ := hT.spans C f.dual.linear
  have hu : IsUnit a := by
    refine isUnit_iff_exists_inv.mpr ⟨a',f.dual.ext fun x => ?_⟩
    rw [mul_assoc,← ha,← ha',one_mul]
  obtain ⟨c,hc⟩ := tate_unit red a hu
  have hc₀ : c ≠ 0 := by
    let := red.domain
    let := Function.Injective.isDomain j f.chart.inj
    intro h
    exact hu.ne_zero (by rw [hc,h,map_zero])
  obtain ⟨e,he,rfl⟩ := hw
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (c*e) (by decide : 0 < 2)
  have hb₀ : b ≠ 0 := fun hn => mul_ne_zero hc₀ he
    (by rw [← hb,hn,zero_pow (by decide : 2 ≠ 0)])
  have h (x : Untwist K G.T) : T ((e • z)*x) = b • C (z*x) := by
    rw [ha,hc,smul_mul_assoc,← Algebra.smul_def,smul_smul,← hb,Algebra.smul_def,
      map_pow,f.dual.linear.square,Algebra.smul_def]
  refine ⟨b,hb₀,?_,h⟩
  simpa only [mul_one,f.unit,Algebra.smul_def] using h 1

/-- The trace construction gives the same map for every frame, even
when ρ itself is unavailable as a character. -/
theorem frames_agree (f : Frame p (G.tateUntwist red.smooth) j C v z)
    {q : d.RootGroups} {j' : Untwist K G.T →ₐ[K] A} {a w : Untwist K G.T}
    (f' : Frame q (G.tateUntwist red.smooth) j' T a w) :
    sectionMap T w = sectionMap C z := by
  obtain ⟨b,_,hb,h⟩ := normalize (red := red) f f'.dual
    (section_scalar (red := red) f q f'.nonzero (frame_highest (red := red) f') f'.square)
  let := red.domain
  let := Function.Injective.isDomain j f.chart.inj
  have he : b = 1 := (algebraMap K (Untwist K G.T)).injective
    (hb.symm.trans (f'.unit.trans (map_one _).symm))
  exact AddMonoidHom.ext fun x => (h x).trans (by rw [he,one_smul])

#print axioms section_scalar
#print axioms product_scalar
#print axioms normalize
#print axioms frames_agree
end EveCartier
end
