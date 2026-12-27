import CharTwo.LocalEquivalence
import CharTwo.LocalGradeEquiv

/-!
# Transport of filtrations by an algebra isomorphism
-/

namespace CharTwo.Local
noncomputable section
open Symbol

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (W : ℕ → Ideal A) [Filtration W] (U : ℕ → Ideal B) [Filtration U]
    (e : A ≃ₐ[K] B) (h : ∀ n x, x ∈ W n ↔ e x ∈ U n)

def filteredMap : Gr W →+* Gr U :=
  mapGr e.toAlgHom.toRingHom (W := W) (V := U) (fun n x => (h n x).mp)

theorem filteredMap_term {n : ℕ} {x : A} (hx : x ∈ W n) :
    filteredMap W U e h (term W n x hx) = term U n (e x) ((h n x).mp hx) :=
  mapGr_term _ _ hx

theorem filteredMap_injective : Function.Injective (filteredMap W U e h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨r, rfl⟩ := grMk_surjective W x
  change grMk U (mapRees e.toAlgHom.toRingHom (W := W) (V := U)
    (fun n a => (h n a).mp) r) = 0 at hx
  apply (grMk_eq_zero_iff W r).mpr
  intro n
  have he := (grMk_eq_zero_iff _ _).mp hx n
  change (r.val.map e.toAlgHom.toRingHom).coeff n ∈ U (n+1) at he
  rw [Polynomial.coeff_map] at he
  exact (h _ _).mpr he

theorem filteredMap_surjective : Function.Surjective (filteredMap W U e h) := by
  intro y
  change y ∈ (filteredMap W U e h).range
  induction y using gr_induction U with
  | zero => exact Subring.zero_mem _
  | add _ _ h₁ h₂ => exact Subring.add_mem _ h₁ h₂
  | hom n y hy =>
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨_, filteredMap_term W U e h ((h n x).mpr hy)⟩

def grCongr : Gr W ≃ₐ[K] Gr U :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective (filteredMap W U e h)
    ⟨filteredMap_injective W U e h, filteredMap_surjective W U e h⟩) fun c => by
      change filteredMap W U e h (algebraMap K (Gr W) c) = _
      rw [gr_algebraMap, gr_algebraMap, filteredMap_term]
      exact term_congr _ (e.commutes c)

theorem grCongr_term {n : ℕ} {x : A} (hx : x ∈ W n) :
    grCongr W U e h (term W n x hx) = term U n (e x) ((h n x).mp hx) :=
  filteredMap_term W U e h hx

theorem grCongr_homogeneous (n : ℕ) (z : Gr W) :
    z ∈ homogeneous W n ↔ grCongr W U e h z ∈ homogeneous U n := by
  rw [mem_homogeneous, mem_homogeneous]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, _, (grCongr_term W U e h hx).symm⟩
  · rintro ⟨y, hy, ht⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨x, (h n x).mpr hy, (grCongr W U e h).injective
      ((grCongr_term W U e h _).trans ht)⟩

/-- The graded comparison, with a given grading predicate on the target. -/
def GradedAt (p : Ideal A) [p.IsPrime] {C : Type} [CommRing C] [Algebra K C] (H : ℕ → C → Prop) :=
    ∃ t : Gr (loc W p) ≃ₐ[K] C, ∀ n (z : Gr (loc W p)), z ∈ homLoc W p n ↔ H n (t z)

def Graded {C : Type} [CommRing C] [Algebra K C] (H : ℕ → C → Prop) :=
    ∃ t : Gr W ≃ₐ[K] C, ∀ n z, z ∈ homogeneous W n ↔ H n (t z)

include e h in
theorem transport_chart (p : Ideal A) [p.IsPrime] (hp : p = W 1) (hm : p.IsMaximal)
    {C : Type} [CommRing C] [Algebra K C] (H : ℕ → C → Prop)
    (hg : Graded (K := K) U H) : GradedAt (K := K) W p H := by
  obtain ⟨f, g⟩ := hg
  obtain ⟨t, _, ht⟩ := transport_grading K W p hp hm ((grCongr W U e h).trans f) H
    (fun n z => (grCongr_homogeneous W U e h n z).trans (g n _))
  exact ⟨t, ht⟩

theorem ChainEquiv.transport {D : Differential K A} {E : Differential K B} (u : ChainEquiv D E)
    (m : Ideal A) (n : Ideal B) (hp : ∀ x, x ∈ m ↔ u.e x ∈ n)
    (p : Ideal D.H) [p.IsPrime] (he : p = L D m 1) (hm : p.IsMaximal)
    {C : Type} [CommRing C] [Algebra K C] (H : ℕ → C → Prop)
    (hg : Graded (K := K) (A := E.H) (L E n) H) :
    GradedAt (K := K) (A := D.H) (L D m) p H :=
  transport_chart (K := K) (A := D.H) (B := E.H) (L D m) (L E n) u.cohomology
    (u.class_order_iff m n hp) p he hm H hg

theorem Split.graded_global {κ : Type} [Finite κ] [CharP K 2] (P : Split κ K)
    [IsDomain P.E₂] (d : ℕ) (h₂ : ringKrullDim P.E₂ < ↑(d+1))
    (hpt : ↑d ≤ ringKrullDim P.AtPoint) :
    Graded (K := K) (A := P.D.H) P.classFiltration P.InDegree := by
  obtain ⟨e, _, hg⟩ := P.classGr_equiv d h₂ hpt
  exact ⟨e, hg⟩

end
end CharTwo.Local
