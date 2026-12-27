import RatByConnecting

/-!
# Lifting connecting maps to the level of equivariant chain maps

For a degree-q map F from the resolution of W to that of Z and a short
exact sequence X → Y → Z, lift F termwise to B with target Y. Its
differential dB + Bd lands in X and is a degree-(q+1) chain map there.
This is the signless convention in characteristic two. Each splitting is
of an epimorphism of coinduced terms, never of the given sequence.
-/

noncomputable section
namespace CharTwo.RatCoh
open Bar.Alternate Bar.FiniteGroup
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {W X Y Z : Rep G}

/-- Factor a morphism through the kernel in a given short exact sequence. -/
theorem Short.factor (s : Short X Y Z) (f : Mor W Y) (hf : ∀ x, s.p (f x) = 0) :
    ∃ u : Mor W X, ∀ x, s.i (u x) = f x := by
  choose u hu using fun x => (s.ker _).mp (hf x)
  exact ⟨{ toFun := u
           map_add' := fun a b => s.mono (by rw [hu, map_add, map_add, hu, hu])
           map_smul' := fun a b => s.mono (by rw [hu, map_smul, map_smul, hu]; rfl) }, hu⟩

variable [Module.Finite K A] {q i j : ℕ}

abbrev Term (X : Rep G) (n : ℕ) := E (stage X n)
abbrev onTerm (f : Mor X Y) (n : ℕ) : Mor (Term X n) (Term Y n) := Emap (stageMap f n)

def termShort (s : Short X Y Z) (n : ℕ) : Short (Term X n) (Term Y n) (Term Z n) where
  i := onTerm s.i n
  p := onTerm s.p n
  mono := by
    unfold onTerm
    rw [← stageShort_i]
    exact (stageShort s n).coind.mono
  exact := by
    unfold onTerm
    rw [← stageShort_i, ← stageShort_p]
    exact (stageShort s n).coind.exact
  epi := by
    unfold onTerm
    rw [← stageShort_p]
    exact (stageShort s n).coind.epi

def sectionTerm (s : Short X Y Z) (j : ℕ) : Mor (Term Z j) (Term Y j) :=
  (Emap_split (stageShort s j).epi).choose

theorem sectionTerm_eq (s : Short X Y Z) (j : ℕ) (x : (Term Z j).space) :
    onTerm s.p j (sectionTerm s j x) = x := by
  unfold onTerm
  rw [← stageShort_p]
  exact (Emap_split (stageShort s j).epi).choose_spec x

theorem nextIndex (h : i+q = j) : i+1+q = j+1 :=
  (Nat.succ_add i q).trans (congrArg Nat.succ h)

/-- A homogeneous map of the underlying injective resolutions. The last
index is explicit to avoid coercing vectors between equal degrees. -/
structure Ladder (W X : Rep G) (q : ℕ) where
  f : ∀ i j, i+q = j → Mor (Term W i) (Term X j)
  comm : ∀ i j (h : i+q = j) x,
    step X j (f i j h x) = f (i+1) (j+1) (nextIndex h) (step W i x)

namespace Ladder

def induced (f : Mor W X) : Ladder W X 0 where
  f i j h := (show i = j from h) ▸ onTerm f i
  comm := by
    intro i j h x
    subst j
    exact step_natural f i x

variable (s : Short X Y Z) (F : Ladder W Z q)

def B (i j : ℕ) (h : i+q = j) : Mor (Term W i) (Term Y j) :=
  (sectionTerm s j).comp (F.f i j h)

theorem pB (h : i+q = j) (x : (Term W i).space) :
    onTerm s.p j (F.B s i j h x) = F.f i j h x :=
  sectionTerm_eq s j _

def diff (i j : ℕ) (h : i+q = j) : Mor (Term W i) (Term Y (j+1)) :=
  (step Y j).comp (F.B s i j h) + (F.B s (i+1) (j+1) (nextIndex h)).comp (step W i)

theorem diff_apply (h : i+q = j) (x : (Term W i).space) :
    F.diff s i j h x = step Y j (F.B s i j h x) +
      F.B s (i+1) (j+1) (nextIndex h) (step W i x) := rfl

theorem diff_comm (h : i+q = j) (x : (Term W i).space) :
    step Y (j+1) (F.diff s i j h x) =
      F.diff s (i+1) (j+1) (nextIndex h) (step W i x) := by
  rw [diff_apply, map_add, diff_apply]
  have sq (V : Rep G) (n : ℕ) (v : (Term V n).space) :
      step V (n+1) (step V n v) = 0 := (resolve V).sq n v
  rw [sq, sq, map_zero, zero_add, add_zero]

variable [CharP K 2]

theorem diff_ker (h : i+q = j) (x : (Term W i).space) :
    onTerm s.p (j+1) (F.diff s i j h x) = 0 := by
  rw [diff_apply, map_add, pB, ← step_natural s.p j, pB, F.comm]
  exact Bar.Resolution.add_self (K := K) _

def nextAt (i j : ℕ) (h : i+q = j) : Mor (Term W i) (Term X (j+1)) :=
  ((termShort s (j+1)).factor (F.diff s i j h) (F.diff_ker s h)).choose

theorem nextAt_eq (h : i+q = j) (x : (Term W i).space) :
    onTerm s.i (j+1) (F.nextAt s i j h x) = F.diff s i j h x :=
  ((termShort s (j+1)).factor (F.diff s i j h) (F.diff_ker s h)).choose_spec _

def nextMap (i j : ℕ) (h : i+(q+1) = j) : Mor (Term W i) (Term X j) :=
  h ▸ F.nextAt s i (i+q) rfl

theorem nextMap_eq (h : i+q = j) (x : (Term W i).space) :
    onTerm s.i (j+1) (F.nextMap s i (j+1) (congrArg Nat.succ h) x) = F.diff s i j h x := by
  subst j
  exact F.nextAt_eq s rfl x

def next : Ladder W X (q+1) where
  f := F.nextMap s
  comm := by
    intro i j h x
    subst j
    apply (termShort s (i+q+1+1)).mono
    change onTerm s.i (i+q+1+1) (step X (i+q+1) (F.nextMap s i (i+q+1) rfl x)) =
      onTerm s.i (i+q+1+1)
        (F.nextMap s (i+1) (i+q+1+1) (congrArg Nat.succ (nextIndex (q := q) (i := i) rfl))
          (step W i x))
    rw [← step_natural, F.nextMap_eq s (j := i+q) rfl,
      F.nextMap_eq s (nextIndex (q := q) (i := i) rfl), F.diff_comm]

end Ladder
end CharTwo.RatCoh
