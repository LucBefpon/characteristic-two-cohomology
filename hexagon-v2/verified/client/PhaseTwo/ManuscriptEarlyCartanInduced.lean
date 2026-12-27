import PhaseTwo.ManuscriptEarlyCartanGrading

/-! # The induced internal grading on the actual height quotients -/

namespace PhaseTwo.Manuscript.Cartan
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.AstraSprint CharTwo.AstraSprint.FaceRegular
open CharTwo.Vertex CharTwo.ExtensionA204.OrbitAndOrdinary PhaseTwo.Manuscript.Hull
open CharTwo.Extension.FaceCartan (cartanFaceFamily cartanFace)
open AddMonoidAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {J : Finset F.P} {L : AddSubgroup F.P} {X : G.AlgebraAction B}
    {a b : F.P} {m n : ℤ} {x y : B}

variable {U : IndexedAlgebra K B ℤ} {ℓ : F.P → ℤ} {q : ℤ}

abbrev part (d : F.Data) (J : Finset F.P) (L : AddSubgroup F.P) (ℓ : F.P → ℤ) :=
  LatticeCut.part (cartanFaceFamily d J) L (fun i => ℓ i.val)

namespace UpperIso
variable (e : UpperIso d J L X) [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
    (D : Decomposition U) (hU : Canonical.Graded U X) (hp : Placed d X U ℓ)

include D hU hp in
theorem top_pure (z : d.W X.rep m) (hz : z.val ∈ U.space q) :
    part d J L ℓ q (e.top red m z) := by
  intro i hi
  change (e.top red _ z).val.val.coeff i = _
  rw [top_coeff]
  split
  · next hm =>
    funext g
    have ht : z.val ∈ d.W X.rep (d.height i.val) := by rw [hm]; exact z.property
    have hv := hp i.val _ (value_highest ht g)
    have hw : value d X.rep i.val g z.val ∈ U.space q :=
      value_mem (graded_stable hU q) hz _ _
    have h : value d X.rep i.val g z.val = 0 := by
      by_contra hn
      exact hi (D.unique hv hw hn)
    rw [h,map_zero]
    rfl
  rfl

include D hU hp in
/-- If the symbol has degree q, applying the original degree projection
retains the entire symbol. -/
theorem project_pure (z : d.W X.rep m) (hz : part d J L ℓ q (e.top red m z)) :
    ∃ y : d.W X.rep m, y.val ∈ U.space q ∧ e.top red m y = e.top red m z := by
  have he := D.equivariant hU q
  let y : d.W X.rep m := ⟨D.proj q z.val,
    (d.split X.rep).level_map (d.split X.rep) (D.proj q) he z.property⟩
  refine ⟨y,D.homogeneous _ _,?_⟩
  apply sections_ext
  intro i
  by_cases hi : ℓ i.val = q
  · rw [top_coeff,top_coeff]
    split
    · next hm =>
      funext g
      have ht : z.val ∈ d.W X.rep (d.height i.val) := by rw [hm]; exact z.property
      have hv := hp i.val _ (value_highest ht g)
      rw [hi] at hv
      change e.scalar i (value d X.rep i.val g (D.proj q z.val)) = _
      rw [← value_map he,D.fixed hv]
    rfl
  exact (e.top_pure red D hU hp y (D.homogeneous _ _) i hi).trans (hz i hi).symm

include D hU hp in
theorem induced (z : d.GrW X) :
    part d J L ℓ q (e.hull red z) ↔
      ∀ m : ℤ, ∃ x : d.W X.rep m, x.val ∈ U.space q ∧
        (d.heightFiltration X).term m x = (d.heightFiltration X).component m z := by
  constructor
  · intro hz m
    obtain ⟨x,hx⟩ := (d.heightFiltration X).component_mem m z
    have h : part d J L ℓ q (e.top red m x) := by
      intro i hi
      change (e.top red _ x).val.val.coeff i = _
      erw [← e.hull_term,hx,e.hull_component]
      split
      · exact hz i hi
      rfl
    obtain ⟨y,hy,he⟩ := e.project_pure red D hU hp x h
    refine ⟨y,hy,e.hull_injective red ?_⟩
    erw [← hx,e.hull_term,e.hull_term,he]
  intro h i hi
  obtain ⟨x,hx,he⟩ := h (d.height i.val)
  have hz := e.top_pure red D hU hp x hx i hi
  change (e.top red _ x).val.val.coeff i = 0 at hz
  erw [← e.hull_term,he,e.hull_component,ite_eq_left rfl] at hz
  exact hz

def associated (I : GoodFiltrationSub d X.rep ⊤) :
    Transfer.Associated K (d.heightFiltration X) (part d J L ℓ) (fun q x => x ∈ U.space q) where
  equiv := (e.equivalence red I).symm
  bottom := negative red d X.rep (by decide)
  induced q z := by
    have h := e.induced red D hU hp (q := q) ((e.equivalence red I).symm z)
    rw [e.hull_symm] at h
    exact h

end UpperIso

end
end PhaseTwo.Manuscript.Cartan
