import PhaseTwo.ManuscriptLineLaw
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Fractions on the Zariski opens of an affine integral scheme

For an R-submodule I of the field of fractions, On I U consists of
fractions belonging to I at every prime of U. For I = 1 this is the
usual regularity condition. On the empty set the condition is vacuous.
Actual sections there will form the zero module.
-/
noncomputable section
namespace SpringerAffine
open PrimeSpectrum TopologicalSpace
open _root_.PhaseTwo.ManuscriptPicard.Grading _root_.PhaseTwo.ManuscriptPicard.Lines
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 120000

abbrev Space (R : Type) [CommRing R] := PrimeSpectrum R
abbrev Open (R : Type) [CommRing R] := Opens (Space R)
abbrev F (R : Type) [CommRing R] [IsDomain R] := FractionRing R

variable {R : Type} [CommRing R] [IsDomain R] {U V : Open R} {p : Space R}
    {I J : Submodule R (F R)} {x y : F R} {f g : R}

def generic (R : Type) [CommRing R] [IsDomain R] : Space R := ⟨⊥,inferInstance⟩

omit [IsDomain R] in
theorem basic_near (hp : p ∈ U) : ∃ f : R, f ∉ p.asIdeal ∧ basicOpen f ≤ U := by
  have h : p ∈ (U : Set (Space R)) := hp
  rw [eq_biUnion_of_isOpen U.isOpen] at h
  obtain ⟨f,hf⟩ := Set.mem_iUnion.mp h
  obtain ⟨hle,hp⟩ := Set.mem_iUnion.mp hf
  exact ⟨f,hp,hle⟩

omit [IsDomain R] in
theorem nz (h : f ∉ p.asIdeal) : f ≠ 0 := fun e => h (e.symm ▸ p.asIdeal.zero_mem)

theorem generic_mem (hp : p ∈ U) : generic R ∈ U := by
  obtain ⟨f,hf,hle⟩ := basic_near hp
  exact hle (show generic R ∈ basicOpen f from nz hf)

theorem generic_basic : generic R ∈ basicOpen f ↔ f ≠ 0 := Iff.rfl

omit [IsDomain R] in
theorem away_mul (hf : f ∉ p.asIdeal) (hg : g ∉ p.asIdeal) : f*g ∉ p.asIdeal :=
  fun h => (p.isPrime.mem_or_mem h).elim hf hg

omit [IsDomain R] in
theorem away_pow (hf : f ∉ p.asIdeal) (n : ℕ) : f^n ∉ p.asIdeal :=
  fun h => hf (p.isPrime.mem_of_pow_mem n h)

/-- Membership in the localization of I at the prime p. -/
def Near (I : Submodule R (F R)) (p : Space R) (x : F R) : Prop :=
  ∃ a : R, a ∉ p.asIdeal ∧ a • x ∈ I

theorem Near.add (hx : Near I p x) (hy : Near I p y) : Near I p (x+y) := by
  obtain ⟨a,ha,hx⟩ := hx
  obtain ⟨b,hb,hy⟩ := hy
  refine ⟨a*b,away_mul ha hb,?_⟩
  rw [smul_add,mul_smul,smul_comm a b]
  exact I.add_mem (I.smul_mem b hx) (by rw [mul_smul]; exact I.smul_mem a hy)

theorem Near.smul (hx : Near I p x) (b : R) : Near I p (b • x) := by
  obtain ⟨a,ha,hx⟩ := hx
  exact ⟨a,ha,by rw [smul_comm]; exact I.smul_mem b hx⟩

theorem Near.mul (hx : Near I p x) (hy : Near J p y) : Near (I*J) p (x*y) := by
  obtain ⟨a,ha,hx⟩ := hx
  obtain ⟨b,hb,hy⟩ := hy
  refine ⟨a*b,away_mul ha hb,?_⟩
  rw [mul_smul,←mul_smul_comm,←smul_mul_assoc]
  exact Submodule.mul_mem_mul hx hy

theorem near (p : Space R) (hx : x ∈ I) : Near I p x :=
  ⟨1,p.isPrime.one_notMem,by rwa [one_smul]⟩

def On (I : Submodule R (F R)) (U : Open R) : Submodule R (F R) where
  carrier := {x | ∀ p ∈ U, Near I p x}
  zero_mem' := fun p _ => near p I.zero_mem
  add_mem' hx hy p hp := (hx p hp).add (hy p hp)
  smul_mem' a _ hx p hp := (hx p hp).smul a

theorem on_iff : x ∈ On I U ↔ ∀ p ∈ U, Near I p x := Iff.rfl

theorem restrict (h : V ≤ U) : On I U ≤ On I V := fun _ hx p hp => hx p (h hp)

theorem constant (U : Open R) : I ≤ On I U := fun _ hx p _ => near p hx

theorem on_mul (hx : x ∈ On I U) (hy : y ∈ On J U) : x*y ∈ On (I*J) U :=
  fun p hp => (hx p hp).mul (hy p hp)

theorem on_basic : x ∈ On I (basicOpen f) ↔ ∃ n : ℕ, f^n • x ∈ I := by
  let D : Ideal R := I.comap (LinearMap.toSpanSingleton R (F R) x)
  constructor
  · intro h
    change f ∈ D.radical
    rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
    rintro P ⟨hle,hP⟩
    by_contra hf
    obtain ⟨a,ha,hm⟩ := h ⟨P,hP⟩ hf
    exact ha (hle hm)
  rintro ⟨n,hn⟩ p hp
  exact ⟨_,away_pow hp n,hn⟩

@[simp] theorem on_top (I : Submodule R (F R)) : On I ⊤ = I := by
  rw [← basicOpen_one]
  ext x
  rw [on_basic]
  simp

abbrev Regular (U : Open R) : Submodule R (F R) := On 1 U

theorem regular_iff : x ∈ Regular U ↔ ∀ p ∈ U, ∃ a b : R, b ∉ p.asIdeal ∧
    x = algebraMap R (F R) a / algebraMap R (F R) b := by
  constructor
  · intro h p hp
    obtain ⟨b,hb,hx⟩ := h p hp
    obtain ⟨a,ha⟩ := Submodule.mem_one.mp hx
    refine ⟨a,b,hb,(eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective R (F R))).mpr
      (nz hb))).mpr ?_⟩
    rw [ha,Algebra.smul_def,mul_comm]
  intro h p hp
  obtain ⟨a,b,hb,e⟩ := h p hp
  refine ⟨b,hb,Submodule.mem_one.mpr ⟨a,?_⟩⟩
  have hn := (map_ne_zero_iff _ (IsFractionRing.injective R (F R))).mpr (nz hb)
  rw [Algebra.smul_def,mul_comm]
  exact ((eq_div_iff hn).mp e).symm

theorem regular_one (U : Open R) : (1 : F R) ∈ Regular U :=
  constant U (Submodule.one_le.mp le_rfl)

theorem reg_mul (hx : x ∈ Regular U) (hy : y ∈ On J U) : x*y ∈ On J U := by
  simpa only [one_mul] using on_mul hx hy

#print axioms generic_mem
#print axioms on_basic
#print axioms on_top
#print axioms regular_iff
#print axioms reg_mul
end SpringerAffine
