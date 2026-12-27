import SpinSplitEquations

/-!
# An affine group representing the split radical-fixing isometries

The coordinate ideal consists of explicit equations on the variable matrix.
Neither the Spin map nor a choice of connected component enters this group.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
open SO (Index End Tail form)
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} {alt : Bool} {R S : Type} [CommRing R] [CommRing S]

abbrev Isom (n : ℕ) (alt : Bool) (R : Type) [CommRing R] :=
  {g : End n alt R // SO.Orthogonal g}

namespace Isom

theorem product {g h : End n alt R} (hg : SO.Orthogonal g) (hh : SO.Orthogonal h) :
    SO.Orthogonal (g*h) := by
  refine ⟨⟨?_,?_⟩,hg.2.mul hh.2⟩
  · intro i t
    simp only [Matrix.mul_apply,hh.1.fixed,Matrix.one_apply,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,hg.1.fixed]
  intro x
  rw [← Matrix.mulVec_mulVec,hg.1.norm,hh.1.norm]

theorem inverse {g : End n alt R} (hg : SO.Orthogonal g) : SO.Orthogonal g⁻¹ := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hg.2
  have he := Matrix.nonsing_inv_mul _ hu
  refine ⟨⟨?_,?_⟩,Matrix.isUnit_nonsing_inv_iff.mpr hg.2⟩
  · intro i t
    have hf := congrArg (fun a : End n alt R => a i (.inr t)) he
    simpa only [Matrix.mul_apply,hg.1.fixed,Matrix.one_apply,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true] using hf
  intro x
  rw [← hg.1.norm (g⁻¹.mulVec x),Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hu,Matrix.one_mulVec]

instance : Group (Isom n alt R) where
  one := ⟨1,⟨fun _ _ => rfl,fun x => by rw [Matrix.one_mulVec]⟩,isUnit_one⟩
  mul x y := ⟨x.val * y.val,product x.property y.property⟩
  inv x := ⟨x.val⁻¹,inverse x.property⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.val y.val z.val)
  one_mul x := Subtype.ext (one_mul x.val)
  mul_one x := Subtype.ext (mul_one x.val)
  inv_mul_cancel x := Subtype.ext (Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp x.property.2))

@[simp] theorem one : (1 : Isom n alt R).val = 1 := rfl
@[simp] theorem mul (x y : Isom n alt R) : (x*y).val = x.val * y.val := rfl
@[simp] theorem inv (x : Isom n alt R) : x⁻¹.val = x.val⁻¹ := rfl

variable {K : Type} [Field K] [CharP K 2] [Algebra K R] [Algebra K S]

def map (n : ℕ) (alt : Bool) (p : R →ₐ[K] S) : Isom n alt R →* Isom n alt S where
  toFun x := ⟨x.val.map p,(equations_test K _).mp
    (((equations_test K _).mpr x.property).map p.toRingHom)⟩
  map_one' := Subtype.ext (map_one p.toRingHom.mapMatrix)
  map_mul' x y := Subtype.ext (map_mul p.toRingHom.mapMatrix x.val y.val)

end Isom

variable (K : Type) [Field K] (n : ℕ) (alt : Bool)

def matrices [CharP K 2] : GroupFunctor K where
  obj T _ _ := Isom n alt T
  group _ _ _ := inferInstance
  map u := Isom.map n alt u
  id _ _ _ _ := rfl
  comp _ _ _ := rfl

abbrev Label := (Index n alt × Tail alt) ⊕ (Letter n × Letter n) ⊕ Letter n
abbrev Poly := MatPoly (Index n alt) K

variable {n alt}

def relation (g : End n alt R) : Label n alt → R
  | .inl (i,t) => g i (.inr t) - (1 : End n alt R) i (.inr t)
  | .inr (.inl (i,j)) => gram g i j - sympJ R n i j
  | .inr (.inr j) => form (g.col (.inl j))

theorem relation_map (g : End n alt R) (f : R →+* S) (i : Label n alt) :
    f (relation g i) = relation (g.map f) i := by
  rcases i with ⟨i,t⟩|⟨i,j⟩|j
  · rw [relation,relation,map_sub]
    exact congrArg (g.map f i (.inr t) - ·)
      (congrArg (fun a : End n alt S => a i (.inr t)) (map_one f.mapMatrix))
  · rw [relation,relation,map_sub]
    exact congrArg₂ (· - ·)
      (congrArg (fun a : Sp.M n S => a i j) (gram_map f g))
      (congrArg (fun a : Sp.M n S => a i j) (Sp.transport f n))
  exact SO.form_map _ f

theorem relation_zero (g : End n alt R) : (∀ i, relation g i = 0) ↔ Equations g := by
  constructor
  · intro h
    exact ⟨fun i t => sub_eq_zero.mp (h (.inl (i,t))),
      Matrix.ext fun i j => sub_eq_zero.mp (h (.inr (.inl (i,j)))),fun j => h (.inr (.inr j))⟩
  intro h i
  rcases i with ⟨i,t⟩|⟨i,j⟩|j
  · exact sub_eq_zero.mpr (h.fixed _ _)
  · rw [relation,h.symp,sub_self]
  exact h.null j

variable (n alt)

def ideal : Ideal (Poly K n alt) := Ideal.span (Set.range (relation (variableMatrix (Index n alt) K)))
abbrev Coord := Poly K n alt ⧸ ideal K n alt
abbrev quotient : Poly K n alt →ₐ[K] Coord K n alt := Ideal.Quotient.mkₐ K (ideal K n alt)
def entry (i j : Index n alt) : Coord K n alt := quotient K n alt (MvPolynomial.X (i,j))

theorem finite : Algebra.FiniteType K (Coord K n alt) :=
  Algebra.FiniteType.of_surjective (quotient K n alt) (Ideal.Quotient.mkₐ_surjective _ _)

variable {K n alt} [Algebra K R] [CharP K 2]

theorem test (p : Poly K n alt →ₐ[K] R) :
    ideal K n alt ≤ RingHom.ker p ↔ SO.Orthogonal ((variableMatrix (Index n alt) K).map p) := by
  rw [← equations_test K,← relation_zero,ideal,Ideal.span_le]
  constructor
  · intro h i
    exact (relation_map _ p.toRingHom i).symm.trans (h (Set.mem_range_self i))
  rintro h _ ⟨i,rfl⟩
  exact (relation_map _ p.toRingHom i).trans (h i)

variable (K)

def eval (g : Isom n alt R) : Coord K n alt →ₐ[K] R :=
  Ideal.Quotient.liftₐ _ (evalMatrix g.val) (by
    have h : ideal K n alt ≤ RingHom.ker (evalMatrix (K := K) g.val) := by
      rw [test,variableMatrix_eval]
      exact g.property
    exact fun _ hp => h hp)

theorem eval_entry (g : Isom n alt R) (i j : Index n alt) :
    eval K g (entry K n alt i j) = g.val i j := evalMatrix_X _ _ _

variable {K}

omit [CharP K 2] in
theorem ext_entries {p q : Coord K n alt →ₐ[K] R}
    (h : ∀ i j, p (entry K n alt i j) = q (entry K n alt i j)) : p = q :=
  Ideal.Quotient.algHom_ext K (MvPolynomial.algHom_ext fun t => h t.1 t.2)

variable (K n alt)

def chart (R : Type) [CommRing R] [Algebra K R] : (Coord K n alt →ₐ[K] R) ≃ Isom n alt R where
  toFun p := ⟨(variableMatrix (Index n alt) K).map (p.comp (quotient K n alt)),(test _).mp (by
    intro a ha
    change p (quotient K n alt a) = 0
    rw [show quotient K n alt a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero])⟩
  invFun := eval K
  left_inv _ := ext_entries fun i j => eval_entry K _ i j
  right_inv x := Subtype.ext (Matrix.ext fun i j => eval_entry K x i j)

def coordinates : (matrices K n alt).Coordinates (Coord K n alt) where
  chart := chart K n alt
  natural _ _ := rfl

abbrev ambient := (coordinates K n alt).groupScheme

def points (R : Type) [CommRing R] [Algebra K R] : (ambient K n alt).Point R ≃* Isom n alt R :=
  (coordinates K n alt).points R

variable {K n alt}

def matrix : (ambient K n alt).Point R →* End n alt R where
  toFun x := (points K n alt R x).val
  map_one' := by rw [map_one,Isom.one]
  map_mul' x y := by rw [map_mul,Isom.mul]

theorem matrix_entry (x : (ambient K n alt).Point R) (i j : Index n alt) :
    matrix x i j = x.eval (entry K n alt i j) := rfl

theorem matrix_injective : Function.Injective (matrix (K := K) (n := n) (alt := alt) (R := R)) :=
  fun _ _ h => (points K n alt R).injective (Subtype.ext h)

theorem matrix_orthogonal (x : (ambient K n alt).Point R) : SO.Orthogonal (matrix x) :=
  (points K n alt R x).property

theorem matrix_range (g : End n alt R) :
    (∃ x : (ambient K n alt).Point R, matrix x = g) ↔ SO.Orthogonal g := by
  constructor
  · rintro ⟨x,rfl⟩
    exact matrix_orthogonal x
  intro hg
  exact ⟨(points K n alt R).symm ⟨g,hg⟩,congrArg Subtype.val
    ((points K n alt R).apply_symm_apply ⟨g,hg⟩)⟩

theorem matrix_extend [Algebra K S] (φ : R →ₐ[K] S) (x : (ambient K n alt).Point R) :
    matrix (Point.extend φ x) = (matrix x).map φ := rfl

theorem quotient_eval (x : (ambient K n alt).Point R) :
    x.eval.comp (quotient K n alt) = evalMatrix (matrix x) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i,j⟩
  exact (evalMatrix_X (K := K) (matrix x) i j).symm

end
end PhaseTwo.ManuscriptLate.SpinComparison
