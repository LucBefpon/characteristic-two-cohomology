import PhaseTwo.NormalOrbitMarked
import PhaseTwo.GaloisLayerProjection

/-! # Detecting a single ground orbit summand in a partial sum of a layer -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B E : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] {G : AffineGroup K A}
    {red : G.Reductive} {X : G.AlgebraAction B}
open HeightField HeightKernel Isotypic

variable (p : ∀ m, Pieces red X m)
    {P Q : Submodule K B}

abbrev Label (p : ∀ m, Pieces red X m) := Σ m : ℤ, (p m).I

def Seen (T : Submodule K B) (l : Label p) : Prop :=
  ∃ x : bound red X l.1, x.val ∈ T ∧
    project (bound red X (l.1-1)) (bound red X l.1) x ∈ (p l.1).space l.2 ∧
    project (bound red X (l.1-1)) (bound red X l.1) x ≠ 0

def Appears (P Q : Submodule K B) (l : Label p) : Prop :=
  Seen p Q l ∧ ¬ Seen p P l

theorem seen_mono (h : P ≤ Q) {l : Label p} : Seen p P l → Seen p Q l := by
  rintro ⟨x,hx,hz,hn⟩
  exact ⟨x,h hx,hz,hn⟩

theorem unseen (l : Label p) : ¬ Seen p ⊥ l := by
  rintro ⟨x,hx,_,hn⟩
  exact hn ((project_zero x).mpr ((Submodule.mem_bot K).mp hx ▸ Submodule.zero_mem _))

theorem seen_level (l : Label p) : Seen p (bound red X l.1) l := by
  obtain ⟨z,hz,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ((p l.1).nonzero l.2)
  obtain ⟨x,rfl⟩ := project_onto _ _ z
  exact ⟨x,x.property,hz,hn⟩

theorem seen_cut (m : ℤ) (S : Finset (p m).I) (i : (p m).I) :
    Seen p ((p m).cut S) ⟨m,i⟩ ↔ i ∈ S := by
  constructor
  · rintro ⟨x,⟨_,hx⟩,hz,hn⟩
    by_contra hi
    exact hn (Submodule.disjoint_def.mp ((p m).partSum_disjoint hi) _ hz hx)
  intro hi
  obtain ⟨x,_,hz,hn⟩ := seen_level p ⟨m,i⟩
  exact ⟨x,⟨x.property,(Finset.le_sup (f := (p m).space) hi) hz⟩,hz,hn⟩

open scoped Classical in
theorem appears_cut (m : ℤ) (S : Finset (p m).I) (i : (p m).I) (hi : i ∉ S)
    (l : Label p) : Appears p ((p m).cut S) ((p m).cut (insert i S)) l ↔ l = ⟨m,i⟩ := by
  constructor
  · rintro ⟨h,h'⟩
    rcases l with ⟨n,j⟩
    have hn : n = m := by
      rcases lt_trichotomy n m with ht|ht|ht
      · apply (h' _).elim
        have hl : bound red X (m-1) ≤ (p m).cut S := by
          refine le_trans ((p m).cut_empty ((height red X).mono (by omega))).ge ?_
          exact (p m).cut_mono (Finset.empty_subset _)
        exact seen_mono p (le_trans ((height red X).mono (show n ≤ m-1 by omega)) hl)
          (seen_level p ⟨n,j⟩)
      · exact ht
      obtain ⟨x,hx,_,hz⟩ := h
      exact (hz ((project_zero x).mpr ((height red X).mono (show m ≤ n-1 by omega)
        ((p m).cut_le _ hx)))).elim
    subst n
    have hj := (seen_cut p m (insert i S) j).mp h
    have e := (Finset.mem_insert.mp hj).resolve_right (mt (seen_cut p m S j).mpr h')
    rw [e]
  rintro rfl
  exact ⟨(seen_cut p _ _ _).mpr (Finset.mem_insert_self _ _),mt (seen_cut p _ _ _).mp hi⟩

end PhaseTwo.NormalOrbit
