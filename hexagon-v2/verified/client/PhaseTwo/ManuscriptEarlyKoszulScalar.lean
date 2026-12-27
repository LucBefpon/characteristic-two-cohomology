import PhaseTwo.ManuscriptEarlyKoszulCompose

/-! # Changes of coefficients preserving the multidegree -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}

variable {U V W : Slots I} {S T : RingParts K A I}
variable {J : Type} [Fintype J]

structure Scalar (R S : RingParts K A I) where
  hom : A →+* A
  mem {a : D I} {x : A} : x ∈ R a → hom x ∈ S a

namespace Scalar
variable (c : Scalar R S)

def mat (f : Arrow R X Y) : Arrow S X Y :=
  ⟨fun i j => c.hom (f.col i j),fun i => rows_iff.mpr fun j => c.mem (f.entry i j)⟩

omit [Fintype I] in
theorem col (f : Arrow R X Y) (i : X.idx) (j : Y.idx) :
    (c.mat f).col i j = c.hom (f.col i j) := rfl

omit [Fintype I] in
theorem act (f : Arrow R X Y) (x : X.idx → A) :
    (c.mat f).act A (c.hom ∘ x) = c.hom ∘ f.act A x := by
  funext j
  simp only [Arrow.apply,Function.comp_apply,col,map_sum,smul_eq_mul,map_mul]

omit [Fintype I] in
theorem comp (g : Arrow R Y Z) (f : Arrow R X Y) :
    c.mat (g.comp f) = (c.mat g).comp (c.mat f) :=
  Arrow.ext fun i => (c.act g (f.col i)).symm

omit [Fintype I] in
theorem zero (X Y : Slots I) : c.mat (Arrow.zero R X Y) = Arrow.zero S X Y :=
  Arrow.ext fun _ => funext fun _ => map_zero c.hom

omit [Fintype I] in
theorem id (X : Slots I) : c.mat (Arrow.id R X) = Arrow.id S X := by
  apply Arrow.ext
  intro i
  funext j
  by_cases h : j = i
  · subst j;simp only [col,Arrow.id,Pi.single_eq_same,map_one]
  · simp only [col,Arrow.id,Pi.single_eq_of_ne h,map_zero]

end Scalar

omit [Fintype I] in
theorem Stage.chain (cols : ∀ i, f.col i ∈ cycles g R.reg (X.deg i)) :
    g.comp f = Arrow.zero R X Z := (g.comp_zero_iff f).mpr cols

theorem Next.exists (h : ∀ j < n, Next R j) : ∃ (X Y : Slots I) (f : Arrow R X Y), Stage R n f := by
  induction n with
  | zero => exact ⟨_,_,_,Stage.start⟩
  | succ n ih =>
    obtain ⟨X,Y,g,hg⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨Z,f,hp,hc,hl,hm⟩ := h n (by omega) g hg
    exact ⟨_,_,f,.step hg hp hc hl hm⟩

end
end PhaseTwo.Manuscript.Koszul
