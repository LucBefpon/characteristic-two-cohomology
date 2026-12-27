import PhaseTwo.ManuscriptLateSpinQuadratic

/-!
# The ambient isometry equations for Corollary 12.4

These are the very matrices and the quadratic form used by the release.  Over
arbitrary characteristic-two rings, including nonreduced rings, preservation
and radical fixation are equivalent to finite equations on the columns.
In particular invertibility follows from these equations.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison
noncomputable section
open CharTwo CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
open SO (Index End Space Tail Vec form quad polar)
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} {alt : Bool} {R S : Type} [CommRing R] [CommRing S]

def block (g : End n alt R) : Sp.M n R := g.submatrix Sum.inl Sum.inl

def row : {b : Bool} → End n b R → Vec n R
  | true, _ => 0
  | false, g => fun i => g (.inr ⟨0,by decide⟩) (.inl i)

def gram (g : End n alt R) := (block g).transpose * sympJ R n * block g

structure Equations (g : End n alt R) : Prop where
  fixed : ∀ i t, g i (.inr t) = (1 : End n alt R) i (.inr t)
  symp : gram g = sympJ R n
  null : ∀ j : Letter n, form (g.col (.inl j)) = 0

variable {g : End n alt R}

theorem recover (h : ∀ i t, g i (.inr t) = (1 : End n alt R) i (.inr t)) :
    SO.lift alt (block g) (row g) = g := by
  ext i j
  cases j with
  | inr t => rw [SO.lift_fixed,h]
  | inl j =>
    cases i with
    | inl i => rfl
    | inr i =>
      cases alt
      · rw [show i = ⟨0,by decide⟩ by exact Subsingleton.elim (α := Fin 1) _ _]
        rfl
      exact Fin.elim0 i

theorem column (g : End n alt R) (i : Letter n) :
    form (g.col (.inl i)) = quad ((block g).col i) + row g i ^ 2 := by
  unfold form
  refine congrArg (quad ((block g).col i) + ·) ?_
  cases alt
  · change (∑ t : Fin 1, _ ) = _
    rw [Fin.sum_univ_one]
    rfl
  change (∑ t : Fin 0, _) = (0 : R) ^ 2
  simp

theorem gram_map (φ : R →+* S) (g : End n alt R) :
    φ.mapMatrix (gram g) = gram (g.map φ) := by
  rw [gram,map_mul,map_mul,Sp.transport,Sp.trans_map]
  rfl

theorem Equations.map (h : Equations g) (φ : R →+* S) : Equations (g.map φ) := by
  constructor
  · intro i t
    rw [Matrix.map_apply,h.fixed,Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  · rw [← gram_map,h.symp,Sp.transport]
  intro j
  exact (SO.form_map _ φ).symm.trans ((congrArg φ (h.null j)).trans (map_zero φ))

section
variable [CharP R 2]

theorem equations_of_preserves (h : SO.Preserves g) : Equations g := by
  have hp (x y : Space n alt R) :
      polar (g.mulVec x ∘ Sum.inl) (g.mulVec y ∘ Sum.inl) =
      polar (x ∘ Sum.inl) (y ∘ Sum.inl) := by
    have he := h.norm (x+y)
    rw [Matrix.mulVec_add,SO.form_add,h.norm,h.norm,SO.form_add] at he
    exact add_left_cancel he
  have he (i : Letter n) : (Pi.single (Sum.inl i) (1:R) : Space n alt R) ∘ Sum.inl =
      Pi.single i (1:R) := by
    ext j
    simp [Pi.single_apply]
  refine ⟨h.fixed,?_,?_⟩
  · ext i j
    have hu := hp (Pi.single (.inl i) 1) (Pi.single (.inl j) 1)
    rw [he,he,Matrix.mulVec_single_one,Matrix.mulVec_single_one,polar,polar,
      Matrix.mulVec_single_one,single_dotProduct,one_mul] at hu
    rw [gram,Matrix.mul_assoc,Matrix.mul_apply]
    exact hu
  intro j
  have hu := h.norm (Pi.single (.inl j) 1)
  rw [Matrix.mulVec_single_one,form,form,he,SO.quad_single] at hu
  simpa only [form,Pi.single_apply,reduceCtorEq,ite_false,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,Finset.sum_const_zero,add_zero] using hu

theorem Equations.orthogonal (h : Equations g) : SO.Orthogonal g := by
  let a : Sp.Mat n R := ⟨block g,h.symp⟩
  have he : alt = true → row g = 0 := by intro h; subst alt; rfl
  have hc (i : Letter n) : quad (a.val.col i) = row g i ^ 2 := by
    apply add_right_cancel (b := row g i ^ 2)
    exact (column g i).symm.trans ((h.null i).trans (CharTwo.add_self_eq_zero _).symm)
  exact recover h.fixed ▸ SO.lift_orthogonal a (row g) he hc

theorem equations_iff (g : End n alt R) : Equations g ↔ SO.Orthogonal g :=
  ⟨Equations.orthogonal,fun h => equations_of_preserves h.1⟩

end

variable (K : Type) [Field K] [CharP K 2] [Algebra K R]

include K in
theorem equations_test (g : End n alt R) : Equations g ↔ SO.Orthogonal g := by
  rcases subsingleton_or_nontrivial R with h|h
  · have he : g = 1 := Subsingleton.elim _ _
    exact ⟨fun _ => ⟨⟨fun _ _ => Subsingleton.elim _ _,fun _ => Subsingleton.elim _ _⟩,
        he.symm ▸ isUnit_one⟩,
      fun _ => ⟨fun _ _ => Subsingleton.elim _ _,Subsingleton.elim _ _,
        fun _ => Subsingleton.elim _ _⟩⟩
  let := charP_of_injective_algebraMap (algebraMap K R).injective 2
  exact equations_iff _

end
end PhaseTwo.ManuscriptLate.SpinComparison
