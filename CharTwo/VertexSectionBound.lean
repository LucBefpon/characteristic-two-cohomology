import CharTwo.VertexHighTransfer
import CharTwo.VertexPositivity

/-!
# The higher-column input may be checked entirely on the section ring

The two families of localizations are graded compatibly. In particular,
a vanishing statement for the section ring, with no information about the
unknown kernel or cokernel in the augmentation terms, suffices to identify
the original cohomology algebra with its punctured sections.
-/

noncomputable section
namespace CharTwo.Vertex

open Cover

set_option autoImplicit false
variable {ι K : Type} [Field K] [CharP K 2] [DecidableEq ι]
    (D : Differential K (Poly ι K))

/-- Regular functions on the puncture localized at the indicated product
of the restricted square classes. -/
abbrev SectionLocal (s : Finset ι) := Chart (images (squareClass D)) s

/-- The degree-`q` part of the localization of the *section ring*. -/
def SectionLocalHom (s : Finset ι) (q : ℤ) (y : SectionLocal D s) : Prop :=
  ∃ (m : ℕ) (z : Puncture D), SectionHom D (q + 2 * (m : ℤ) * s.card) z ∧
    y * loc (images (squareClass D)) s (∏ i ∈ s, images (squareClass D) i) ^ m =
      loc (images (squareClass D)) s z

/-- Čech vanishing on the section ring, using the images of the square
classes as defining functions. Column `p+2` and internal degree `q`. -/
def SectionHigh (D : Differential K (Poly ι K)) : Prop :=
  ∀ (p : ℕ) (q : ℤ), 0 < ((p+2 : ℕ) : ℤ) + q →
    ExactAt (images (squareClass D)) (SectionLocalHom D) (p+1) q

theorem forward_product (s : Finset ι) :
    forward (squareClass D) s (localize D s (∏ i ∈ s, squareClass D i)) =
      loc (images (squareClass D)) s (∏ i ∈ s, images (squareClass D) i) := by
  rw [forward_loc]
  exact congrArg (loc (images (squareClass D)) s) (images_prod (squareClass D) s).symm

variable {D} {s : Finset ι} {q : ℤ} {x : Local D s}

theorem LocalHom.forward_mem (hx : LocalHom D s q x) :
    SectionLocalHom D s q (forward (squareClass D) s x) := by
  obtain ⟨m,z,hz,he⟩ := hx
  refine ⟨m,restrict D (D.cls z),SectionHom.global hz,?_⟩
  have h := congrArg (forward (squareClass D) s) he
  rw [map_mul,map_pow,forward_product,forward_loc] at h
  exact h

variable [Fintype ι]

theorem SectionHom.onOpen_mem (hs : s.Nonempty) {y : Puncture D} (hy : SectionHom D q y) :
    LocalHom D s q (onOpen (squareClass D) hs y) := by
  have hi := Classical.choose_spec hs
  rw [onOpen_apply _ hs hi]
  exact (hy _).change _

theorem LocalHom.of_forward (hs : s.Nonempty)
    (hx : SectionLocalHom D s q (forward (squareClass D) s x)) : LocalHom D s q x := by
  obtain ⟨m,z,hz,he⟩ := hx
  have he' : x * localize D s (∏ i ∈ s, squareClass D i) ^ m =
      onOpen (squareClass D) hs z := by
    apply (forward_bijective (squareClass D) hs).1
    rw [map_mul,map_pow,forward_product,forward_onOpen,he]
  obtain ⟨n,w,hw,hf⟩ := hz.onOpen_mem hs
  refine ⟨m+n,w,?_,?_⟩
  · rw [show q + 2 * ((m+n : ℕ) : ℤ) * s.card =
        q + 2 * (m : ℤ) * s.card + 2 * (n : ℤ) * s.card by push_cast; ring]
    exact hw
  rw [pow_add,← mul_assoc,he',hf]

theorem grades_correspond (D : Differential K (Poly ι K)) :
    Correspond (squareClass D) (LocalHom D) (SectionLocalHom D) where
  zero := localHom_zero D
  preserve := fun _ _ _ hx => hx.forward_mem
  reflect := fun hs _ _ hx => LocalHom.of_forward hs hx

theorem higher_on_sections (D : Differential K (Poly ι K)) (p : ℕ) (q : ℤ) :
    Vanishes D (p+1) q ↔ ExactAt (images (squareClass D)) (SectionLocalHom D) (p+1) q :=
  (grades_correspond D).higher p q

theorem high_iff_sectionHigh : HighColumns D ↔ SectionHigh D :=
  forall_congr' fun p => forall_congr' fun q =>
    imp_congr_ctx Iff.rfl fun _ => higher_on_sections D p q

/-- The geometric vanishing may be supplied solely on the section ring. -/
theorem vertex_of_sectionHigh (h : Quadratic D) [Module.Finite D.H ↥(Puncture D)]
    [IsReduced ↥(Puncture D)] [Nontrivial ↥(Puncture D)] (hu : SectionHigh D) :
    Function.Bijective (restrict D) :=
  vertex_of_finite h (high_iff_sectionHigh.mpr hu)

end CharTwo.Vertex
