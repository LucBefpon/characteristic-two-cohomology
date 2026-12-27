import CharTwo.VertexAnyHigh
import CharTwo.VertexConeFinite
import CharTwo.VertexNormalizeOrigin
import CharTwo.VertexModuleParameters

/-!
# Constructing quadratic parameters on the actual punctured section ring

A linear normalization of the reduced cone gives degree-two cohomology
classes by squaring linear lifts. These classes cut out just the vertex.
Their restrictions form a homogeneous system of parameters on the
section ring. All constructions precede the vertex isomorphism.
-/

noncomputable section
namespace CharTwo.Vertex

open Cover MvPolynomial Normalize Regular
set_option autoImplicit false

section
variable {σ K R S A : Type} [Field K] [CommRing R] [CommRing S] [CommRing A]
    [Algebra K R] [Algebra K S] [Algebra K A] [Fintype σ]

theorem push_radical (f : R →+* S) (r : σ → R) {a : R}
    (ha : a ∈ (generated r Finset.univ).radical) :
    f a ∈ (generated (f ∘ r) Finset.univ).radical := by
  obtain ⟨n,hn⟩ := ha
  refine ⟨n,?_⟩
  rw [← map_pow]
  have hle : generated r Finset.univ ≤ Ideal.comap f (generated (f ∘ r) Finset.univ) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact generator_mem _ hi
  exact hle hn

theorem injective_after_restriction [IsAlgClosed K]
    (j : R →+* S) (hj : ∀ x, j (algebraMap K R x) = algebraMap K S x)
    (e : R →ₐ[K] A) (hker : ∀ a, j a = 0 → e a = 0)
    {w : σ → A} {L : Submodule K A} (h : Normalized L w)
    {r : σ → R} (hr : ∀ i, e (r i) = w i ^ 2) :
    Function.Injective (aeval (R := K) (j ∘ r)) := by
  let f : R →ₐ[K] S := { j with commutes' := hj }
  change Function.Injective (aeval (R := K) (f ∘ r))
  have hf : f.comp (aeval r) = aeval (f ∘ r) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    rfl
  have he : e.comp (aeval r) = aeval (fun i => w i ^ 2) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X,hr]
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  rw [← hf,AlgHom.comp_apply] at hp
  exact (map_eq_zero_iff _ h.square_injective).mp (by rw [← he]; exact hker _ hp)

end

variable {ι σ K : Type} [Field K] {D : Differential K (Poly ι K)}

theorem linear_lift {x : D.Cone} (hx : x ∈ linearForms D) :
    ∃ p : Poly ι K, p.IsHomogeneous 1 ∧ D.restrict p = x := by
  have hle : linearForms D ≤ (homogeneousSubmodule ι K 1).map D.restrict.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨X i,(mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X K i),rfl⟩
  obtain ⟨p,hp,he⟩ := hle hx
  exact ⟨p,(mem_homogeneousSubmodule _ _).mp hp,he⟩

variable [CharP K 2]

theorem square_lift {x : D.Cone} (hx : x ∈ linearForms D) :
    ∃ z : D.cycles, Hom 2 z.val ∧ D.eval (D.cls z) = x ^ 2 := by
  obtain ⟨p,hp,rfl⟩ := linear_lift hx
  refine ⟨squareCycles D p,?_,(map_pow D.restrict p 2)⟩
  change Hom 2 (p ^ 2)
  exact hom_nat.mpr (by simpa only [one_mul] using hp.pow 2)

omit [CharP K 2] in
theorem eval_at_point {x : ι → K} (hx : ZeroOf D x) (a : D.H) :
    pointEval hx a = coneEval hx (D.eval a) := by
  obtain ⟨z,rfl⟩ := D.cls_surjective a
  rfl

variable [IsAlgClosed K] [Fintype ι] [Fintype σ]

/-- The chosen classes generate an ideal containing a power of every
square coordinate. This uses the Nullstellensatz on cohomology itself. -/
theorem normalized_radical (h : Quadratic D) {w : σ → D.Cone}
    (hw : Normalized (linearForms D) w) {r : σ → D.H}
    (hr : ∀ i, D.eval (r i) = w i ^ 2) (j : ι) :
    squareClass D j ∈ Ideal.radical (R := D.H) (generated r Finset.univ) := by
  let := D.cohomology_finiteType
  apply (vanishes_iff_radical (R := D.H) K _ _).mp
  intro f hf
  obtain ⟨x,hx,rfl⟩ := character_point f
  have hzero (i : σ) : coneEval hx (w i) = 0 := by
    have he : pointEval hx (r i) = 0 := hf (generator_mem r (Finset.mem_univ i))
    rw [eval_at_point hx,hr,map_pow] at he
    exact IsNilpotent.eq_zero ⟨_,he⟩
  have hxj := hw.over_origin (scales_linearForms h) (coneEval hx) hzero (variable_linear D j)
  rw [coneEval_restrict,aeval_X] at hxj
  rw [pointEval_squareClass,hxj,zero_pow (by decide : 2 ≠ 0)]

variable [DecidableEq ι] [IsDomain D.Cone]

omit [IsAlgClosed K] [Fintype ι] in
theorem restriction_eval_zero (hd : TwoDirections D) (a : D.H)
    (ha : restrict D a = 0) : D.eval a = 0 := by
  obtain ⟨x,hx,hn⟩ := hd.nonzero
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have he : D.eval (squareClass D i) ≠ 0 := by
    intro hz
    have hu := eval_at_point hx (squareClass D i)
    rw [pointEval_squareClass,hz,map_zero] at hu
    exact pow_ne_zero 2 hi hu
  obtain ⟨m,hm⟩ := (res_ker (squareClass D) a).mp ha i
  have h := congrArg D.eval hm
  rw [map_mul,map_pow,map_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero m he)

omit [Fintype ι] in
set_option maxHeartbeats 400000 in
theorem independent_restricted_squares (hd : TwoDirections D) {w : σ → D.Cone}
    (hw : Normalized (linearForms D) w) {a : σ → D.H} (ha : ∀ i, D.eval (a i) = w i ^ 2) :
    Function.Injective (aeval (R := K) (restrict D ∘ a)) :=
  injective_after_restriction (R := D.H) (S := ↥(Puncture D)) (A := D.Cone) (r := a)
    (restrict D) (fun x => (IsScalarTower.algebraMap_apply K D.H ↥(Puncture D) x).symm)
    D.eval (restriction_eval_zero hd) hw ha

omit [IsDomain D.Cone] [IsAlgClosed K] in
set_option maxHeartbeats 800000 in
theorem finite_restricted_squares [Module.Finite D.H ↥(Puncture D)]
    (h : Quadratic D) (hn : NoNegative D) {r : σ → ↥(Puncture D)}
    (hr : ∀ i, SectionHom D 2 (r i))
    (hf : ∀ j, images (squareClass D) j ∈ (generated r Finset.univ).radical) :
    (aeval (R := K) r).toRingHom.Finite := by
  let := finite_residue_of_radical h hf
  exact Grading.finite_aeval (K := K) (R := ↥(Puncture D)) (r := r) (sectionGrading h hn) hr

set_option maxHeartbeats 400000 in
theorem section_system_of_normalization [Module.Finite D.H ↥(Puncture D)]
    (h : Quadratic D) (hn : NoNegative D) (hd : TwoDirections D)
    {w : σ → D.Cone} (hw : Normalized (linearForms D) w) :
    ∃ r : σ → ↥(Puncture D), QuadraticSystem K r (SectionHom D) := by
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice fun i => square_lift (hw.1 i)
  let a : σ → D.H := fun i => D.cls (z i)
  let r : σ → ↥(Puncture D) := restrict D ∘ a
  have ha : ∀ i, D.eval (a i) = w i ^ 2 := fun i => (hz i).2
  have hr : ∀ i, SectionHom D 2 (r i) :=
    fun i => SectionHom.global (z := z i) (hz i).1
  have hf : ∀ j, images (squareClass D) j ∈ (generated r Finset.univ).radical :=
    fun j => push_radical (R := D.H) (S := ↥(Puncture D)) (restrict D) a
      (normalized_radical h hw ha j)
  exact ⟨r,hr,independent_restricted_squares hd hw ha,finite_restricted_squares h hn hr hf⟩

/-- Existence of a genuine homogeneous parameter system with at least two
parameters on the punctured equalizer. -/
theorem section_system (h : Quadratic D) (hd : TwoDirections D)
    (hl : ∀ (x : ι → K) (hx : ZeroOf D x), x ≠ 0 → IsReduced (PointLocal hx)) :
    ∃ (σ : Type) (_ : Fintype σ) (_ : Nontrivial σ) (r : σ → ↥(Puncture D)),
      QuadraticSystem K r (SectionHom D) := by
  obtain ⟨hf,hdom⟩ := sections_of_local h hd hl
  obtain ⟨σ,hσ,hn,w,hw⟩ := normalize_cone h hd
  exact ⟨σ,hσ,hn,section_system_of_normalization h (noNegative_of_finite h) hd hw⟩

end CharTwo.Vertex
