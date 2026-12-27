import PhaseTwo.ManuscriptEarlyKoszulMatrix
import PhaseTwo.ManuscriptEarlyKoszulFill

/-! # Composition of degree-preserving maps and lifting of chain maps -/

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

namespace Arrow

omit [Fintype I] in
theorem ext {p : Arrow R X Y} (h : ∀ i, f.col i = p.col i) : f = p := by
  cases f;cases p
  congr
  exact funext h

def comp (g : Arrow R Y Z) (f : Arrow R X Y) : Arrow R X Z :=
  ⟨fun i => g.act A (f.col i),fun i => g.graded (f.mem i)⟩

def id (R : RingParts K A I) (X : Slots I) : Arrow R X X :=
  ⟨fun i => Pi.single i 1,fun i => rows_single _ i (by rw [sub_self];exact R.unit)⟩

omit [Fintype I] in
theorem comp_col (g : Arrow R Y Z) (f : Arrow R X Y) (i : X.idx) :
    (g.comp f).col i = g.act A (f.col i) := rfl

omit [Fintype I] in
theorem comp_act (g : Arrow R Y Z) (f : Arrow R X Y)
    {B : Type} [AddCommGroup B] [Module A B] (x : X.idx → B) :
    (g.comp f).act B x = g.act B (f.act B x) := (action_comp g.col f.col x).symm

omit [Fintype I] in
theorem assoc (k : Arrow R Z U) (g : Arrow R Y Z) (f : Arrow R X Y) :
    (k.comp g).comp f = k.comp (g.comp f) :=
  ext fun i => comp_act k g (f.col i)

omit [Fintype I] in
theorem id_act (R : RingParts K A I) (X : Slots I)
    {B : Type} [AddCommGroup B] [Module A B] (x : X.idx → B) :
    (id R X).act B x = x := by
  funext i
  rw [apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [id,Pi.single_eq_same,one_smul]
  · exact fun j _ hj => by simp only [id,Pi.single_eq_of_ne (Ne.symm hj),zero_smul]

omit [Fintype I] in
theorem id_comp (f : Arrow R X Y) : (id R Y).comp f = f :=
  ext fun _ => id_act _ _ _

omit [Fintype I] in
theorem comp_id (f : Arrow R X Y) : f.comp (id R X) = f := ext f.basis

omit [Fintype I] in
theorem zero_comp (f : Arrow R X Y) (Z : Slots I) :
    (zero R Y Z).comp f = zero R X Z := ext fun _ => zero_apply _

omit [Fintype I] in
theorem comp_zero (f : Arrow R X Y) (Z : Slots I) :
    f.comp (zero R Z X) = zero R Z Y := ext fun _ => map_zero _

omit [Fintype I] in
theorem comp_zero_iff (g : Arrow R Y Z) (f : Arrow R X Y) :
    g.comp f = zero R X Z ↔ ∀ i, f.col i ∈ cycles g R.reg (X.deg i) :=
  ⟨fun h i => cycles_iff.mpr ⟨f.mem i,congrArg (fun p => p.col i) h⟩,
    fun h => ext (fun i => (cycles_iff.mp (h i)).2)⟩

end Arrow

theorem Leads.factor (h : Leads n f g) (hu : U.Pure (n+1)) {k : Arrow R U Y}
    (hk : g.comp k = Arrow.zero R U Z) : ∃ p : Arrow R U X, f.comp p = k := by
  choose p hp he using fun i =>
    h (U.deg i) (by rw [hu i];omega) _ ((g.comp_zero_iff k).mp hk i)
  exact ⟨⟨p,hp⟩,Arrow.ext he⟩

theorem Stage.cancel (hf : Stage R (n+1) f) (hu : U.Pure (n+1)) {p q : Arrow R U X}
    (h : f.comp p = f.comp q) : p = q := by
  apply Arrow.ext
  intro i
  apply sub_eq_zero.mp
  apply hf.small (a := U.deg i) (by omega) _ (hu i).le
  refine cycles_iff.mpr ⟨Submodule.sub_mem _ (p.mem i) (q.mem i),?_⟩
  rw [map_sub,sub_eq_zero]
  exact congrArg (fun k => k.col i) h

end
end PhaseTwo.Manuscript.Koszul
