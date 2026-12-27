import PhaseTwo.GaloisLayerOccurrence
import PhaseTwo.GaloisLayerProjection

/-! # One quotient and its unique occurrence after adjoining the lower degrees -/

noncomputable section
namespace PhaseTwo.GaloisLayer
open CharTwo CharTwo.AffineGroup HeightKernel GaloisFiltration
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {K A M : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M]
    {H : AffineGroup K A} {V : H.Representation M} {T P Q : Submodule K M}
    {D : ℕ → Submodule K M} {R : ℕ → ℤ → Submodule K M}

variable (b : Basis T D R) (a : Layers V R)
open GroundFiltration

/-- The base is zero for the degree filtration and all lower degrees for the full one. -/
def Step (base : ℕ → Submodule K M) (P Q : Submodule K M) (l : Label a) : Prop :=
  Nonempty (GaloisFiltration.Factor V (a l.1 l.2.1).pair.layer P Q
    ((a l.1 l.2.1).space l.2.2)) ∧
  (∀ c, Appears a P Q c ↔ c = l) ∧
  ∃ S : Finset (a l.1 l.2.1).I, l.2.2 ∉ S ∧
    P = base l.1 ⊔ (a l.1 l.2.1).cut S ∧
    Q = base l.1 ⊔ (a l.1 l.2.1).cut (insert l.2.2 S)

def Link (base : ℕ → Submodule K M) (P Q : Submodule K M) : Prop :=
  P ≤ Q ∧ V.CoeffStable Q ∧ (P = Q ∨ ∃ l, Step a base P Q l)

include b

theorem next_link (q : ℕ) (m : ℤ) (S : Finset (a q m).I) (i : (a q m).I) (hi : i ∉ S) :
    Link a (fun _ => ⊥) ((a q m).cut S) ((a q m).cut (insert i S)) := by
  obtain ⟨f⟩ := (a q m).next hi
  exact ⟨f.le,f.stable,Or.inr ⟨⟨q,m,i⟩,⟨f⟩,appears_cut b a q m S i hi,S,hi,
    (bot_sup_eq _).symm,(bot_sup_eq _).symm⟩⟩

theorem append {q : ℕ} (h : Link a (fun _ => ⊥) P Q) (hQ : Q ≤ D q) :
    Link a (cutoff D) (cutoff D q ⊔ P) (cutoff D q ⊔ Q) := by
  refine ⟨sup_le_sup_left h.1 _,GaloisFiltration.stable_sup (cutoff_stable b a q) h.2.1,?_⟩
  rcases h.2.2 with rfl|⟨l,⟨f⟩,he,S,hi,hp,hq⟩
  · exact Or.inl rfl
  have hd := (seen_degree b a l q).mp (seen_mono a hQ ((he l).mpr rfl).1)
  have hf := f.append (b.sum.π q) (cutoff_stable b a q) (b.cutoff_ker q)
    (fun x hx => b.sum.fixes q x (hQ hx))
  refine Or.inr ⟨l,⟨hf⟩,fun c => (appears_sup b a f.le hQ c).trans (he c),S,hi,?_,?_⟩
  · rw [hp,bot_sup_eq,←hd]
  rw [hq,bot_sup_eq,←hd]

end PhaseTwo.GaloisLayer
