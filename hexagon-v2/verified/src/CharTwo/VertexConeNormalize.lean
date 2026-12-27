import CharTwo.VertexDirections

/-!
# Homogeneous polynomial parameters on the reduced zero locus

Two nonproportional zeros suffice for the lower bound of two on the
number of parameters. Commutativity of the chosen vectors is unnecessary.
-/

noncomputable section
namespace CharTwo.Vertex

open MvPolynomial Normalize
set_option autoImplicit false

variable {ι K : Type} [Field K] {D : Differential K (Poly ι K)} {x : ι → K}

theorem ZeroOf.smul (hx : ZeroOf D x) (h : Quadratic D) (t : K) : ZeroOf D (t • x) := by
  intro i
  rw [(h i).aeval_smul,hx i,smul_zero]

/-- Evaluation of the reduced coordinate algebra at a zero. -/
def coneEval (hx : ZeroOf D x) : D.Cone →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ (aeval x) (by
    have hm : D.equations ≤ RingHom.ker (aeval x) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact hx.annihilates a
    rintro a ⟨n,hn⟩
    have he : aeval x (a^n) = 0 := hm hn
    rw [map_pow] at he
    exact IsNilpotent.eq_zero ⟨_,he⟩)

@[simp] theorem coneEval_restrict (hx : ZeroOf D x) (a : Poly ι K) :
    coneEval hx (D.restrict a) = aeval x a := rfl

theorem cone_character (f : D.Cone →ₐ[K] K) :
    ∃ (x : ι → K) (hx : ZeroOf D x), f = coneEval hx := by
  let x : ι → K := fun i => f (D.restrict (X i))
  have he : f.comp D.restrict = aeval x := aeval_unique _
  have hx : ZeroOf D x := by
    intro i
    rw [← he,AlgHom.comp_apply,D.restrict_boundary,map_zero]
  refine ⟨x,hx,?_⟩
  apply AlgHom.ext
  intro a
  obtain ⟨p,rfl⟩ := D.restrict_surjective a
  exact DFunLike.congr_fun he p

/-- The degree-one subspace of the reduced coordinate algebra. -/
def linearForms (D : Differential K (Poly ι K)) : Submodule K D.Cone :=
  Submodule.span K (Set.range fun i => D.restrict (X i))

theorem variable_linear (D : Differential K (Poly ι K)) (i : ι) :
    D.restrict (X i) ∈ linearForms D := Submodule.subset_span ⟨i,rfl⟩

theorem scales_linearForms (h : Quadratic D) : Scales (linearForms D) := by
  intro f t
  obtain ⟨x,hx,rfl⟩ := cone_character f
  refine ⟨coneEval (hx.smul h t),?_⟩
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [coneEval_restrict,coneEval_restrict,aeval_X,aeval_X]
    rfl
  | zero => rw [map_zero,map_zero,mul_zero]
  | add _ _ _ _ ha hb => rw [map_add,map_add,ha,hb,mul_add]
  | smul c x _ hx => rw [map_smul,map_smul,hx,smul_eq_mul,smul_eq_mul,mul_left_comm]

/-- Two rational points whose projective directions differ. -/
def TwoDirections (D : Differential K (Poly ι K)) : Prop :=
  ∃ (x y : ι → K), ZeroOf D x ∧ ZeroOf D y ∧ ∃ i j : ι, x i * y j ≠ x j * y i

theorem TwoDirections.nonzero (hd : TwoDirections D) :
    ∃ x : ι → K, ZeroOf D x ∧ x ≠ 0 := by
  obtain ⟨x,y,hx,_,i,j,he⟩ := hd
  exact ⟨x,hx,by rintro rfl; exact he (by simp)⟩

variable [IsAlgClosed K] [Fintype ι] [IsDomain D.Cone]

/-- A homogeneous Noether normalization by at least two linear forms. -/
theorem normalize_cone (h : Quadratic D) (hd : TwoDirections D) :
    ∃ (σ : Type) (_ : Fintype σ) (_ : Nontrivial σ) (w : σ → D.Cone),
      Normalized (linearForms D) w := by
  let : Algebra.FiniteType K D.Cone := Algebra.FiniteType.of_surjective _ D.restrict_surjective
  let v := fun i => D.restrict (X i)
  have he : aeval (R := K) v = D.restrict := (aeval_unique D.restrict).symm
  have hg : Function.Surjective (aeval (R := K) v) := by rw [he]; exact D.restrict_surjective
  obtain ⟨σ,hσ,w,hw⟩ := normalize v (linearForms D) (variable_linear D) hg
  obtain ⟨x,y,hx,hy,i,j,hij⟩ := hd
  have hn : Nontrivial σ := by
    apply hw.nontrivial (scales_linearForms h) _ _ (variable_linear D i) (variable_linear D j)
    apply independent_of_minor _ _ (coneEval hx) (coneEval hy)
    simpa only [coneEval_restrict,aeval_X] using hij
  exact ⟨σ,hσ,hn,w,hw⟩

end CharTwo.Vertex
