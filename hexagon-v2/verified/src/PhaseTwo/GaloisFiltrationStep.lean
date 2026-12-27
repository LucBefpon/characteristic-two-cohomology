import PhaseTwo.GaloisFiltrationOccurrence
import PhaseTwo.GaloisFiltrationAppend

/-! # The shape and occurrence of every proper step in the two filtrations -/

noncomputable section
namespace PhaseTwo.GaloisFiltration
open CharTwo CharTwo.AffineGroup CohomologyHeight HeightKernel
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 580000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {H : AffineGroup K A} {U : Increasing K R} {X : H.AlgebraAction R}
    {Y : H.AlgebraAction U.Gr} {D : ℕ → Submodule K R}
    {E I : Type} [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
variable (b : Basis U X Y D) (r : Columns U Y D E I)
open GroundFiltration
open scoped Classical

/-- In a degree the base is zero. For the whole algebra it is the sum of all lower degrees. -/
def Columns.Step (X : H.AlgebraAction R) (base : ℕ → Submodule K R)
    (P Q : Submodule K R) (a : r.s.Index) : Prop :=
  Nonempty (Factor X.rep Y.rep P Q (r.s.piece a)) ∧
  (∀ c, r.Appears P Q c ↔ c = a) ∧
  ∃ S : Finset r.s.Index, a ∉ S ∧
    P = base (r.degree a) ⊔ r.cut (r.degree a) (r.height a) S ∧
    Q = base (r.degree a) ⊔ r.cut (r.degree a) (r.height a) (insert a S)

def Columns.Link (X : H.AlgebraAction R) (base : ℕ → Submodule K R)
    (P Q : Submodule K R) : Prop :=
  P ≤ Q ∧ X.rep.CoeffStable Q ∧ (P = Q ∨ ∃ a, r.Step X base P Q a)

variable {P Q : Submodule K R} {q : ℕ}

include b in
theorem Columns.next (S : Finset r.s.Index) (a : r.s.Index) (ha : a ∉ S) :
    r.Link X (fun _ => ⊥) (r.cut (r.degree a) (r.height a) S)
      (r.cut (r.degree a) (r.height a) (insert a S)) := by
  let f := r.single b S a ha
  exact ⟨f.le,f.stable,Or.inr ⟨a,⟨f⟩,r.appears_cut b S a ha,S,ha,
    (bot_sup_eq _).symm,(bot_sup_eq _).symm⟩⟩

include b in
theorem Basis.cutoff_stable (q : ℕ) : X.rep.CoeffStable (cutoff D q) := by
  induction q with
  | zero =>
    rw [cutoff_zero]
    exact GaloisFiltration.stable_bot _
  | succ q ih =>
    rw [cutoff_succ]
    exact GaloisFiltration.stable_sup ih (b.stable q)

include b in
theorem Columns.append (h : r.Link X (fun _ => ⊥) P Q) (hQ : Q ≤ D q) :
    r.Link X (cutoff D) (cutoff D q ⊔ P) (cutoff D q ⊔ Q) := by
  refine ⟨sup_le_sup_left h.1 _,GaloisFiltration.stable_sup (b.cutoff_stable q) h.2.1,?_⟩
  rcases h.2.2 with rfl|⟨a,⟨f⟩,he,S,ha,hp,hq⟩
  · exact Or.inl rfl
  have hd := (r.seen_degree_iff b a q).mp (r.seen_mono hQ ((he a).mpr rfl).1)
  have hf := f.append (b.sum.π q) (b.cutoff_stable q) (b.cutoff_ker q)
    (fun x hx => b.sum.fixes q x (hQ hx))
  refine Or.inr ⟨a,⟨hf⟩,fun c => (r.appears_sup b f.le hQ c).trans (he c),S,ha,?_,?_⟩
  · rw [hp,bot_sup_eq,hd]
  rw [hq,bot_sup_eq,hd]

end PhaseTwo.GaloisFiltration
