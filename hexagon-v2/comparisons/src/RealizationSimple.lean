import PhaseTwo.ManuscriptSteinbergExtremal
import PhaseTwo.ManuscriptEarlyFormsHighest

/-!
# A principal function generates the irreducible of its exact highest weight

An upper-fixed vector can be found in the cyclic span of *any* nonzero
element. In the cyclic span of a principal function, it must be a nonzero
multiple of that function. To prove the root-monoid condition we use the
negative root parameters and density, without substituting a height bound.
-/

noncomputable section
namespace PhaseTwo.Manuscript.Forms.Realization

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data} {a : D.P} {x : B}

theorem spanInside {S : Submodule L B} (hs : Weights.Stable H.regularR S)
    (hx : x ∈ S) : BigCell.cyclic H x ≤ S :=
  Submodule.span_le.mpr (by rintro _ ⟨u,rfl⟩; exact hs u _ hx)

variable [Infinite L]

/-- A nonzero submodule of this principal cyclic span contains the generator. -/
theorem containsGenerator [Algebra.FiniteType L B] [IsDomain B] (g : Geometry E)
    (hx : BigCell.Principal E a x) {S : Submodule L B} (hs : Weights.Stable H.regularR S)
    (hle : S ≤ BigCell.cyclic H x) (hn : S ≠ ⊥) : x ∈ S := by
  obtain ⟨y,hy,hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨V,e,hi,hc,_,he,hm⟩ := BigCell.translated g.separating E hy0
  let z := e (V.b V.top)
  have hz : z ∈ S := spanInside hs hy (hc _)
  have hz0 : z ≠ 0 := fun eq => V.b.ne_zero V.top (hi (eq.trans (map_zero e).symm))
  have hfix : ∀ u ∈ upper E, H.regularR u z = z := by
    intro u hu
    unfold z
    rw [he,V.upper_fixed g _ hm u hu]
  have heq : z = H.ε z • x := hx.fixed g (hle hz) hfix
  have hne : H.ε z ≠ 0 := fun h => hz0 (heq.trans (by rw [h,zero_smul]))
  have hmem : H.ε z • x ∈ S := by rw [← heq]; exact hz
  simpa only [inv_smul_smul₀ hne] using S.smul_mem (H.ε z)⁻¹ hmem

theorem principalSimple [Algebra.FiniteType L B] [IsDomain B] (g : Geometry E)
    (hx : BigCell.Principal E a x) {M : Type} [AddCommGroup M] [Module L M]
    (V : H.Representation M) (e : M →ₗ[L] B) (hi : Function.Injective e)
    (hc : ∀ y, e y ∈ BigCell.cyclic H x)
    (he : ∀ u y, H.regularR u (e y) = e (V.onPoints u y)) : SimpleAction V.onPoints := by
  intro S hs hn
  have h : Weights.Stable H.regularR (S.map e) := by
    rintro u _ ⟨y,hy,rfl⟩
    exact ⟨_,hs u _ hy,(he _ _).symm⟩
  have hm : S.map e ≤ BigCell.cyclic H x := by
    rintro _ ⟨y,_,rfl⟩
    exact hc y
  have hne : S.map e ≠ ⊥ := by
    obtain ⟨y,hy,hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    exact (S.map e).ne_bot_iff.mpr ⟨e y,⟨y,hy,rfl⟩,(map_ne_zero_iff e hi).mpr hy0⟩
  have hgen := spanInside h (containsGenerator g hx h hm hne)
  apply Submodule.eq_top_iff'.mpr
  intro y
  obtain ⟨z,hz,eq⟩ := hgen (hc y)
  exact hi eq ▸ hz

/-- A nonzero matrix entry of a product of negative root parameters
lowers the weight by an actual nonnegative integral sum of positive roots. -/
theorem negativeSupport (V : CrossSection.Highest D)
    {u : H.Point L} (hu : u ∈ BigCell.lower E) (i j : V.I) (h : V.mat u i j ≠ 0) :
    V.wt j - V.wt i ∈ AddSubmonoid.closure (E.roots : Set D.P) := by
  unfold BigCell.lower at hu
  induction hu using Submonoid.closure_induction generalizing i j with
  | mem u hu =>
    obtain ⟨b,hb,p,t,rfl⟩ := hu
    by_cases hij : i = j
    · rw [hij,sub_self]; exact AddSubmonoid.zero_mem _
    obtain ⟨n,hn,he⟩ := V.off_diagonal p hij t h
    rw [he,smul_neg,← sub_eq_add_neg,sub_sub_cancel]
    have hm := (AddSubmonoid.closure (E.roots : Set D.P)).nsmul_mem
      (AddSubmonoid.subset_closure hb) n.toNat
    rwa [← natCast_zsmul,Int.toNat_of_nonneg hn.le] at hm
  | one =>
    rw [map_one,Matrix.one_apply] at h
    have hij : i = j := by_contra fun he => h (ite_eq_right he)
    rw [hij,sub_self]
    exact AddSubmonoid.zero_mem _
  | mul u v _ _ iu iv =>
    rw [map_mul,Matrix.mul_apply] at h
    obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hk
    rw [← sub_add_sub_cancel (V.wt j) (V.wt k) (V.wt i)]
    exact AddSubmonoid.add_mem _ (iv _ _ hr) (iu _ _ hl)

variable [Algebra.FiniteType L B] [IsDomain B]

/-- The lower orbit of an upper-fixed weight vector spans a simple
representation. This tests every linear functional on that orbit. -/
theorem lowerDetects (g : Geometry E) {M : Type} [AddCommGroup M] [Module L M]
    {V : H.Representation M} {v : M} (hs : SimpleAction V.onPoints)
    (hn : v ≠ 0) (hw : v ∈ E.weights.eig V.onPoints a)
    (hu : ∀ u ∈ upper E, V.onPoints u v = v)
    {f : Module.Dual L M} (hf : ∀ u ∈ BigCell.lower E, f (V.onPoints u v) = 0) :
    f = 0 := by
  have he : V.coeff f v = 0 := by
    apply BigCell.dense g
    intro u h t w h'
    rw [← H.regular_apply,V.regular_coeff,map_mul,mul_apply_eq_comp,hu w h',
      map_mul,mul_apply_eq_comp,(E.eig_iff V).mp hw,map_smul,map_smul,hf u h,smul_zero]
  apply LinearMap.ker_eq_top.mp
  apply hs.span hn
  intro u
  apply LinearMap.mem_ker.mpr
  rw [← V.regular_coeff,he,map_zero]
  rfl

theorem highestFromSimple (g : Geometry E) (V : CrossSection.Highest D)
    (hm : ∀ j, E.height (V.wt j) ≤ E.height (V.wt V.top))
    (hs : SimpleAction V.ρ.onPoints) :
    Highest E V.ρ (V.wt V.top) (V.b V.top) := by
  have hw := (E.eig_iff V.ρ).mpr (fun t => V.diag t V.top)
  refine ⟨V.b.ne_zero _,hw,?_⟩
  intro j y hy hn
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one L hn
  obtain ⟨i,rfl⟩ := BigCell.weight_present V f y j (fun t => by
    rw [(E.eig_iff V.ρ).mp hy,map_smul,hf,smul_eq_mul,mul_one])
  by_contra h
  have he : V.b.coord i = 0 := by
    refine lowerDetects g hs (V.b.ne_zero _) hw (V.upper_fixed g V.top hm) ?_
    intro u hu
    rw [← V.ρ.regular_coeff]
    change V.mat u i V.top = 0
    exact by_contra fun hn' => h (negativeSupport V hu _ _ hn')
  have h1 := LinearMap.congr_fun he (V.b i)
  rw [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_eq_same,
    LinearMap.zero_apply] at h1
  exact one_ne_zero h1

/-- From a regular principal function to the exact rational representation,
highest-vector predicate and simplicity used by the release. -/
theorem irreducibleOfFunction (g : Geometry E) (h : BigCell.Realizes E a) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module L M) (_ : Module.Finite L M)
      (V : H.Representation M) (v : M), Highest E V a v ∧ SimpleAction V.onPoints := by
  obtain ⟨x,hx⟩ := h
  have hn : x ≠ 0 := fun eq => one_ne_zero (hx.one.symm.trans (by rw [eq,map_zero]))
  obtain ⟨V,e,hi,hc,_,he,hm⟩ := BigCell.translated g.separating E hn
  have hs := principalSimple g hx V.ρ e hi hc he
  obtain ⟨ht,_⟩ := hx.extremal g e hi hc he V.top hm
  exact ⟨V.V,V.add,V.module,Module.Finite.of_basis V.b,V.ρ,V.b V.top,
    ht ▸ highestFromSimple g V hm hs,hs⟩

#print axioms irreducibleOfFunction

end PhaseTwo.Manuscript.Forms.Realization
