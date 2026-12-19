import CharTwo.VertexExtension
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# The negative-degree endpoint from finite generation over cohomology

The punctured section ring has a finite homogeneous decomposition for
each element. Every finitely generated cohomology submodule therefore has
a uniform lower bound on its degrees. A homogeneous integral element of
negative degree must be nilpotent, since all its powers belong to one
such submodule. Reducedness eliminates these nilpotents.
-/

noncomputable section
namespace CharTwo.Vertex

set_option autoImplicit false

variable {ι K : Type} [Field K] [CharP K 2] [DecidableEq ι]
    {D : Differential K (Poly ι K)} {x y : Puncture D} {p q : ℤ}

theorem SectionHom.mul (hx : SectionHom D p x) (hy : SectionHom D q y) :
    SectionHom D (p+q) (x*y) := fun i => (hx i).mul (hy i)

theorem SectionHom.pow (hx : SectionHom D p x) (n : ℕ) :
    SectionHom D (n*p) (x^n) := fun i => (hx i).pow n

variable [Fintype ι] (h : Quadratic D)

/-- Additive form of the projection on sections. -/
def sectionProj (h : Quadratic D) (q : ℤ) : ↥(Puncture D) →+ ↥(Puncture D) :=
  AddMonoidHom.mk' (sectionPart h q) fun x y =>
    Subtype.ext (funext fun i => map_add (project h {i} q) (x.val i) (y.val i))

theorem SectionHom.proj_self (hx : SectionHom D p x) :
    sectionProj h p x = x := by
  apply Subtype.ext
  funext i
  exact ((hx i).project_eq h p).trans (ite_eq_left rfl)

theorem SectionHom.proj_other (hx : SectionHom D p x) (hne : q ≠ p) :
    sectionProj h q x = 0 := by
  apply Subtype.ext
  funext i
  exact ((hx i).project_eq h q).trans (ite_eq_right hne)

/-- Vanishing below `-N`. -/
def Bounded (h : Quadratic D) (N : ℕ) (y : Puncture D) : Prop :=
  ∀ p : ℤ, p < -(N : ℤ) → sectionProj h p y = 0

theorem section_bounded (y : Puncture D) : ∃ N, Bounded h N y := by
  obtain ⟨T,hT⟩ := sections_sum h y
  let N := T.sup (fun q => (-q).toNat)
  refine ⟨N,?_⟩
  intro p hp
  rw [← hT,map_sum]
  apply Finset.sum_eq_zero
  intro q hq
  have hle : (-q).toNat ≤ N := Finset.le_sup (f := fun q => (-q).toNat) hq
  exact (sectionPart_hom h q y).proj_other h (by omega)

variable {h} {N M : ℕ}

theorem Bounded.mono (hx : Bounded h N x) (hle : N ≤ M) : Bounded h M x :=
  fun p hp => hx p (by omega)

theorem Bounded.add (hx : Bounded h N x) (hy : Bounded h N y) :
    Bounded h N (x+y) := by
  intro p hp
  rw [map_add,hx _ hp,hy _ hp,add_zero]

theorem Bounded.smul (hx : Bounded h N x) (a : D.H) : Bounded h N (a • x) := by
  intro p hp
  obtain ⟨z,rfl⟩ := D.cls_surjective a
  rw [← h.sum_cls z, Finset.sum_smul, map_sum]
  apply Finset.sum_eq_zero
  intro n _
  let w : D.cycles := ⟨component n z.val, h.component_cycle _ z⟩
  have hw : Hom (n : ℤ) w.val := component_hom _ _
  obtain ⟨T,hT⟩ := sections_sum h x
  change sectionProj h p (D.cls w • x) = 0
  rw [← hT, Finset.smul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro q _
  have hs : D.cls w • sectionPart h q x = restrict D (D.cls w) * sectionPart h q x :=
    Algebra.smul_def _ _
  rw [hs]
  by_cases hq : q < -(N : ℤ)
  · have he : sectionPart h q x = 0 := hx q hq
    rw [he, mul_zero, map_zero]
  exact ((SectionHom.global hw).mul (sectionPart_hom h q x)).proj_other h (by omega)

theorem bounded_module (h : Quadratic D) {A : Submodule D.H ↥(Puncture D)} (hA : A.FG) :
    ∃ N : ℕ, ∀ y ∈ A, Bounded h N y := by
  obtain ⟨S,rfl⟩ := hA
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice (section_bounded h)
  let N := S.sup f
  refine ⟨N,?_⟩
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact (hf x).mono (Finset.le_sup (f := f) hx)
  | zero => exact fun _ _ => map_zero _
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.smul a

theorem SectionHom.negative_nilpotent (h : Quadratic D) (hx : SectionHom D q x)
    (hq : q < 0) {A : Submodule D.H ↥(Puncture D)} (hA : A.FG)
    (hp : ∀ n : ℕ, x ^ n ∈ A) : IsNilpotent x := by
  obtain ⟨N,hN⟩ := bounded_module h hA
  have hlt : ((N+1 : ℕ) : ℤ) * q < -(N : ℤ) := by
    have := Int.mul_le_mul_of_nonneg_left (show q ≤ -1 by omega)
      (show 0 ≤ ((N+1 : ℕ) : ℤ) by omega)
    rw [mul_neg, mul_one] at this
    omega
  refine ⟨N+1,?_⟩
  exact ((hx.pow (N+1)).proj_self h).symm.trans (hN _ (hp (N+1)) _ hlt)

theorem SectionHom.integral_negative (h : Quadratic D) (hx : SectionHom D q x)
    (hq : q < 0) (hint : IsIntegral D.H x) : IsNilpotent x := by
  let A := Algebra.adjoin D.H ({x} : Set ↥(Puncture D))
  have hA : Module.Finite D.H ↥A := Algebra.finite_adjoin_simple_of_isIntegral hint
  have hfg : A.toSubmodule.FG :=
    (Module.Finite.iff_fg (N := A.toSubmodule)).mp hA
  have ha : x ∈ A := Algebra.subset_adjoin (Set.mem_singleton x)
  exact hx.negative_nilpotent h hq hfg fun n => A.pow_mem ha n

/-- The finiteness and reducedness supplied by the punctured-open argument
already suffice to rule out negative sections. -/
theorem noNegative_of_finite (h : Quadratic D) [Module.Finite D.H ↥(Puncture D)]
    [IsReduced ↥(Puncture D)] : NoNegative D := by
  intro q hq y hy
  apply IsNilpotent.eq_zero
  exact hy.negative_nilpotent h hq
    (Module.Finite.fg_top (R := D.H) (M := ↥(Puncture D))) (fun _ => Submodule.mem_top)

/-- A version of the vertex proposition avoiding the separate grading
assumption on the negative part of the puncture. -/
theorem vertex_of_finite (h : Quadratic D) [Module.Finite D.H ↥(Puncture D)]
    [IsReduced ↥(Puncture D)] [Nontrivial ↥(Puncture D)] (hu : HighColumns D) :
    Function.Bijective (restrict D) :=
  vertex h hu (noNegative_of_finite h)

end CharTwo.Vertex
