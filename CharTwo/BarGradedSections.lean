import CharTwo.BarGradedIndexed
import CharTwo.BarGradedStepAction
import CharTwo.CascadeLattice

/-!
# Costandard modules and height quotients as external direct sums

Each weight-labelled entry is the actual space of regular functions with
the prescribed opposite Borel transformation law.
-/

noncomputable section

open scoped DirectSum

namespace CharTwo.AffineGroup.Flag.Data

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {F : G.Flag} [Infinite K] (d : F.Data)

abbrev SectionSum := d.cartanFamily.SectionSum

def sectionEquiv : d.SectionSum ≃ₐ[K] d.Cartan := d.cartanFamily.sectionSumEquiv

def sectionEntry (i : d.Λ) : d.nabla i.val →ₗ[K] d.SectionSum :=
  DirectSum.lof K d.Λ d.cartanFamily.coefficient i

theorem sectionEquiv_section (i : d.Λ) (x : d.nabla i.val) :
    d.sectionEquiv (d.sectionEntry i x) = d.cartanFamily.incl i x :=
  d.cartanFamily.sectionSumEquiv_of i x

theorem sectionEquiv_coeff (z : d.SectionSum) (i : d.Λ) :
    (d.sectionEquiv z).val.coeff i = (z i).val :=
  d.cartanFamily.sectionSumEquiv_coeff i z

theorem section_mul {i j : d.Λ} (x : d.nabla i.val) (y : d.nabla j.val) :
    d.sectionEntry i x * d.sectionEntry j y =
      d.sectionEntry (i+j) ⟨x.val*y.val, d.nabla_mul x.property y.property⟩ :=
  d.cartanFamily.section_mul x y

theorem section_one : d.sectionEntry 0 ⟨1,d.nabla_one⟩ = 1 := d.cartanFamily.section_one

def sectionPiece (f : F.P → ℤ) (q : ℤ) : Submodule K d.SectionSum :=
  (d.cartanPiece f q).comap d.sectionEquiv.toLinearMap

theorem mem_sectionPiece (f : F.P → ℤ) (q : ℤ) (z : d.SectionSum) :
    z ∈ d.sectionPiece f q ↔ ∀ i : d.Λ, f i.val ≠ q → z i = 0 := by
  change (∀ i : d.Λ, f i.val ≠ q → (d.sectionEquiv z).val.coeff i = 0) ↔ _
  simp only [d.sectionEquiv_coeff, Subtype.ext_iff]
  rfl

theorem sectionPiece_negative {f : F.P → ℤ} (hf : ∀ i : d.Λ, 0 ≤ f i.val)
    {q : ℤ} (hq : q < 0) : d.sectionPiece f q = ⊥ := by
  refine le_bot_iff.mp fun z hz => ?_
  rw [Submodule.mem_bot]
  apply DirectSum.ext
  intro i
  exact (d.mem_sectionPiece f q z).mp hz i (ne_of_gt (hq.trans_le (hf i)))

theorem sectionPiece_zero {f : F.P → ℤ} (hf : ∀ i : d.Λ, f i.val = 0 ↔ i = 0) :
    d.sectionPiece f 0 = LinearMap.range (d.sectionEntry 0) := by
  ext z
  rw [d.mem_sectionPiece]
  constructor
  · intro h
    refine ⟨z 0,?_⟩
    apply DirectSum.ext
    intro i
    change DirectSum.component K d.Λ d.cartanFamily.coefficient i
      (DirectSum.lof K d.Λ d.cartanFamily.coefficient 0 (z 0)) = z i
    rw [DirectSum.component.of]
    by_cases hi : i = 0
    · subst i
      simp
    · rw [dite_eq_right (Ne.symm hi),h i ((hf i).not.mpr hi)]
  · rintro ⟨x,rfl⟩ i hi
    change DirectSum.component K d.Λ d.cartanFamily.coefficient i
      (DirectSum.lof K d.Λ d.cartanFamily.coefficient 0 x) = 0
    erw [DirectSum.component.of,dite_eq_right (Ne.symm ((hf i).not.mp hi))]

variable (X : G.AlgebraAction B)

/-- The sum of the actual quotients Wₘ / Wₘ₋₁. -/
abbrev HeightSum := (d.heightFiltration X).StepSum

def heightTerm (m : ℤ) (x : B) (hx : x ∈ d.W X.rep m) : d.HeightSum X :=
  (d.heightFiltration X).stepTerm m ⟨x,hx⟩

theorem heightTerm_mul {m n : ℤ} {x y : B} (hx : x ∈ d.W X.rep m) (hy : y ∈ d.W X.rep n) :
    d.heightTerm X m x hx * d.heightTerm X n y hy =
      d.heightTerm X (m+n) (x*y) (d.W_mul X hx hy) :=
  (d.heightFiltration X).stepTerm_mul ⟨x,hx⟩ ⟨y,hy⟩

theorem heightTerm_one :
    d.heightTerm X 0 1 (d.W_one X) = 1 := (d.heightFiltration X).stepTerm_one

theorem heightTerm_zero_iff {m : ℤ} {x : B} (hx : x ∈ d.W X.rep m) :
    d.heightTerm X m x hx = 0 ↔ x ∈ d.W X.rep (m-1) :=
  (d.heightFiltration X).stepTerm_zero_iff m ⟨x,hx⟩

theorem heightSum_piece (P : Submodule K B) (z : d.HeightSum X) :
    z ∈ (d.heightFiltration X).stepPart P ↔
      d.inducedPiece X P ((d.heightFiltration X).stepSumEquiv z) := by
  rw [Increasing.stepPart_rees]
  refine ⟨fun h m => ?_, fun h m => ?_⟩
  · obtain ⟨⟨x,hx⟩,hp,he⟩ := h m
    exact ⟨x,hx,hp,he⟩
  · obtain ⟨x,hx,hp,he⟩ := h m
    exact ⟨⟨x,hx⟩,hp,he⟩

end CharTwo.AffineGroup.Flag.Data
