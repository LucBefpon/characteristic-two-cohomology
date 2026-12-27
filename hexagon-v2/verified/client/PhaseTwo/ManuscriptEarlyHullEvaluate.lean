import PhaseTwo.ManuscriptEarlyHullLift
import CharTwo.HeightProduct

/-! # Faithful evaluation of the section rows in Lemma 3.1 -/

namespace PhaseTwo.Manuscript.Hull
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol PhaseTwo.HeightKernel CharTwo.ExtensionA204.OrbitAndOrdinary
open scoped TensorProduct DirectSum
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {V : G.Representation M} {Z : G.Representation N}
    {P Q S T U : Submodule K M} {a b : F.P} {m n : ℤ} {x y : M}

open AddMonoidAlgebra
variable {B : Type} [CommRing B] [Algebra K B] {X : G.AlgebraAction B}

/-- A finite formal sum of values, indexed by the full character lattice.
The same group element is used in each weight. -/
def indexed (g : G.Point K) (z : Row d X.rep m) (a : F.P) : B :=
  if h : d.height a = m then read (d := d) (m := m) ⟨a,h⟩ g z else 0

theorem indexed_finite (g : G.Point K) (z : Row d X.rep m) :
    (Function.support (indexed g z)).Finite := by
  classical
  refine (z.support.finite_toSet.image (fun i => i.val)).subset ?_
  intro a ha
  change indexed g z a ≠ 0 at ha
  unfold indexed at ha
  split at ha
  · next h =>
    refine ⟨⟨a,h⟩,DFinsupp.mem_support_iff.mpr ?_,rfl⟩
    intro hz
    apply ha
    rw [read_apply,hz,map_zero]
  exact (ha rfl).elim

def evaluate (d : F.Data) (X : G.AlgebraAction B) (m : ℤ) (g : G.Point K) :
    Row d X.rep m →ₗ[K] AddMonoidAlgebra B F.P where
  toFun z := .ofCoeff (Finsupp.ofSupportFinite _ (indexed_finite g z))
  map_add' y z := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro a
    change indexed g (y+z) a = indexed g y a + indexed g z a
    unfold indexed
    split
    · exact map_add _ _ _
    exact (zero_add _).symm
  map_smul' c z := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro a
    change indexed g (c • z) a = c • indexed g z a
    unfold indexed
    split
    · exact map_smul _ _ _
    exact (smul_zero _).symm

theorem evaluate_coeff (g : G.Point K) (z : Row d X.rep m) (a : F.P) :
    (evaluate d X m g z).coeff a =
      if h : d.height a = m then read (d := d) (m := m) ⟨a,h⟩ g z else 0 := rfl

theorem evaluate_pure (g : G.Point K) (i : Label d m) (f : d.nabla i.val)
    (v : Highest d X.rep i.val) :
    evaluate d X m g (DirectSum.lof K _ (Factor d X.rep) i (f ⊗ₜ[K] v)) =
      single i.val (f.val g • v.val) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  rw [evaluate_coeff,coeff_single]
  by_cases ha : a = i.val
  · subst a
    rw [dite_eq_left i.property,read_pure,ite_eq_left rfl,Finsupp.single_eq_same]
  rw [Finsupp.single_eq_of_ne ha]
  split
  · rw [read_pure,ite_eq_right ha]
  rfl

variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)

include red in
theorem evaluate_ext {y z : Row d X.rep m}
    (he : ∀ g, evaluate d X m g y = evaluate d X m g z) : y = z := by
  apply read_ext red
  intro i g
  have h := congrArg (fun t : AddMonoidAlgebra B F.P => t.coeff i.val) (he g)
  change (evaluate d X m g y).coeff i.val = (evaluate d X m g z).coeff i.val at h
  rw [evaluate_coeff,evaluate_coeff,dite_eq_left i.property,dite_eq_left i.property] at h
  exact h

/-- The projected orbit, with one term for each top label. -/
def orbit (d : F.Data) (X : G.AlgebraAction B) (m : ℤ) (g : G.Point K) :
    d.W X.rep m →ₗ[K] AddMonoidAlgebra B F.P :=
  (evaluate d X m g).comp (rows red d X.rep m)

theorem orbit_coeff (g : G.Point K) (x : d.W X.rep m) (a : F.P) :
    (orbit red d X m g x).coeff a = if d.height a = m then value d X.rep a g x.val else 0 := by
  rw [orbit,LinearMap.comp_apply,evaluate_coeff]
  split
  · exact read_rows red _ _ _
  rfl

end
end PhaseTwo.Manuscript.Hull
