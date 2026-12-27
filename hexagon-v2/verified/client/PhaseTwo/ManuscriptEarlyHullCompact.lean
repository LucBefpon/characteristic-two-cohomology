import PhaseTwo.ManuscriptEarlyHullGather

/-! # Finite lifts for all top weights in a finite space -/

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

variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
include red

/-- All sections of a fixed label need only a finite-dimensional
submodule because the induced module itself is finite-dimensional. -/
theorem small_sections (hs : Weights.Stable V.onPoints S) (hl : Lifts d V m P S)
    (i : Label d m) (v : M) (hv : v ∈ P) (hh : v ∈ Highest d V i.val) :
    ∃ Q, Small V S Q ∧ ∀ f : d.nabla i.val, ∃ x ∈ Q, Single V i v f x := by
  let _ : Module.Finite K (d.nabla i.val) := (d.orderSectionData red).finite i.val
  let b := Module.finBasis K (d.nabla i.val)
  let C := fun j (Q : Submodule K M) => ∃ x ∈ Q, Single V i v (b j) x
  have mono : ∀ j Q T, Q ≤ T → C j Q → C j T := by
    rintro j Q T h ⟨x,hx,h'⟩
    exact ⟨x,h hx,h'⟩
  have h : ∀ j ∈ Finset.univ, ∃ Q, Small V S Q ∧ C j Q := by
    intro j _
    obtain ⟨x,hx,h'⟩ := hl i v hv hh (b j)
    obtain ⟨Q,hq,hx'⟩ := small_orbit hs hx
    exact ⟨Q,hq,x,hx',h'⟩
  obtain ⟨Q,hq,he⟩ := gather Finset.univ C mono h
  refine ⟨Q,hq,fun f => ?_⟩
  change f ∈ section_lifts V i v Q
  rw [← b.sum_repr f]
  exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (he j hj)

/-- Only finitely many labels occur in the projections of one vector. -/
theorem small_projections (hs : Weights.Stable V.onPoints S) (hl : Lifts d V m P S)
    (hp : Weights.Stable V.onPoints P) (ht : P ≤ d.W V m) (hx : x ∈ P) :
    ∃ Q, Small V S Q ∧ ∀ i : Label d m, ∀ f : d.nabla i.val,
      value d V i.val 1 x ∈ vector_lifts V i f Q := by
  obtain ⟨I,hI⟩ := value_support d V x
  let C := fun a (Q : Submodule K M) => ∀ h : d.height a = m,
    ∀ f : d.nabla a, ∃ y ∈ Q, Single V (d := d) (m := m) ⟨a,h⟩ (value d V a 1 x) f y
  have mono : ∀ a Q T, Q ≤ T → C a Q → C a T := by
    intro a Q T h h' ha f
    obtain ⟨y,hy,he⟩ := h' ha f
    exact ⟨y,h hy,he⟩
  have h : ∀ a ∈ I, ∃ Q, Small V S Q ∧ C a Q := by
    intro a _
    by_cases ha : d.height a = m
    · have ht' : x ∈ d.W V (d.height a) := by rw [ha]; exact ht hx
      obtain ⟨Q,hq,he⟩ := small_sections red hs hl ⟨a,ha⟩ (value d V a 1 x)
        (value_mem hp hx _ _) (value_highest ht' _)
      exact ⟨Q,hq,fun _ => he⟩
    exact ⟨⊥,small_bot _ _,fun h' => (ha h').elim⟩
  obtain ⟨Q,hq,he⟩ := gather I C mono h
  refine ⟨Q,hq,fun i f => ?_⟩
  by_cases hi : i.val ∈ I
  · exact he i.val hi i.property f
  rw [hI _ hi]
  exact Submodule.zero_mem _

/-- One finite-dimensional stable space suffices for every top multiplicity
vector from P and every section of its corresponding induced module. -/
theorem small_lifts (hs : Weights.Stable V.onPoints S) (hl : Lifts d V m P S)
    (hp : Weights.Stable V.onPoints P) (ht : P ≤ d.W V m) [Module.Finite K P] :
    ∃ Q, Small V S Q ∧ Lifts d V m P Q := by
  let b := Module.finBasis K P
  let C := fun j (Q : Submodule K M) => ∀ i : Label d m, ∀ f : d.nabla i.val,
    value d V i.val 1 (b j).val ∈ vector_lifts V i f Q
  have mono : ∀ j Q T, Q ≤ T → C j Q → C j T := by
    intro j Q T h h' i f
    obtain ⟨y,hy,he⟩ := h' i f
    exact ⟨y,h hy,he⟩
  obtain ⟨Q,hq,he⟩ := gather Finset.univ C mono
    (fun j _ => small_projections red hs hl hp ht (b j).property)
  refine ⟨Q,hq,fun i v hv hh f => ?_⟩
  change v ∈ vector_lifts V i f Q
  let y : P := ⟨v,hv⟩
  have h : ∑ j, (b.repr y) j • (b j).val = v := by
    simpa only [Submodule.coe_sum,Submodule.coe_smul] using
      congrArg Subtype.val (b.sum_repr y)
  rw [← value_one hh.2,← h,map_sum]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (he j hj i f)

end
end PhaseTwo.Manuscript.Hull
