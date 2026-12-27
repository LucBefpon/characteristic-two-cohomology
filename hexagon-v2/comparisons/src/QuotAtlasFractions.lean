import Char2AtlasBaseAction
import CharTwo.VertexOrbitOpenGlobal

/-!
Evaluate regular sections on a Zariski open in an affine integral scheme.
The test algebra is arbitrary. A fraction valid on the open gives a
cross-multiplied equation even at tests where its denominator is a nonunit.
-/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false

variable {K R E S T : Type} [Field K] [CommRing R] [Algebra K R] [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T] {U : Set R}

def zariski (U : Set R) : Opens (PrimeSpectrum R) := ⟨locus U, open_locus U⟩

theorem mem_zariski (p : PrimeSpectrum R) :
    p ∈ zariski U ↔ ∃ b ∈ U, b ∉ p.asIdeal := by
  change p ∉ zeroLocus U ↔ _
  rw [mem_zeroLocus, Set.not_subset]
  rfl

abbrev Sections (K : Type) [Field K] {R : Type} [CommRing R] [Algebra K R]
    (E : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E]
    [IsFractionRing R E] (U : Set R) := Sec (Base.rings K R E) (zariski U)

namespace Sections

def Fraction (s : Sections K E U) (b a : R) : Prop :=
  ∀ x : zariski U, s.val x * algebraMap R E b = algebraMap R E a

def Values (s : Sections K E U) (p : Test K U S) (v : S) : Prop :=
  ∀ b a : R, Fraction s b a → v * p.val b = p.val a

theorem local_fraction (s : Sections K E U) (x : zariski U) :
    ∃ b a : R, b ∉ x.val.asIdeal ∧ Fraction s b a := by
  obtain ⟨b,a,hb,ha⟩ := (Base.mem_iff K x.val _).mp (sec_mem s x)
  refine ⟨b,a,hb,fun y => ?_⟩
  rw [(Base.chart K R E).one_value (fun _ _ => Base.cover K R E _) s y x,ha]

theorem denominators (s : Sections K E U) (p : Test K U S) :
    Covers p.val {b | ∃ a, Fraction s b a} := by
  apply (covers_iff _ _).mpr
  intro q
  have hx : comap p.val.toRingHom q ∈ zariski U := (covers_iff _ _).mp p.property q
  obtain ⟨b,a,hb,ha⟩ := local_fraction s ⟨_,hx⟩
  exact (mem_zariski _).mpr ⟨b,⟨a,ha⟩,hb⟩

theorem cross (p : Test K U S) (s : Sections K E U) {a b c d : R}
    (h : Fraction s b a) (k : Fraction s d c) :
    p.val a * p.val d = p.val b * p.val c := by
  nontriviality S
  obtain ⟨M,hM⟩ := Ideal.exists_maximal S
  let x : zariski U := ⟨_, (covers_iff _ _).mp p.property ⟨M,hM.isPrime⟩⟩
  rw [← map_mul,← map_mul]
  apply congrArg p.val
  apply IsFractionRing.injective R E
  rw [map_mul,map_mul,← h x,← k x,mul_assoc,mul_left_comm]

/-- The ideal of multipliers for which the system admits a simultaneous
solution. Each denominator belongs to it by cross multiplication. -/
def multipliers (s : Sections K E U) (p : Test K U S) : Ideal S where
  carrier := {t | ∃ v : S, ∀ b a, Fraction s b a → v * p.val b = t * p.val a}
  zero_mem' := ⟨0,fun _ _ _ => by rw [zero_mul,zero_mul]⟩
  add_mem' := by
    rintro t u ⟨v,hv⟩ ⟨w,hw⟩
    exact ⟨v+w,fun b a h => by rw [add_mul,add_mul,hv b a h,hw b a h]⟩
  smul_mem' := by
    rintro r t ⟨v,hv⟩
    exact ⟨r*v,fun b a h => by rw [smul_eq_mul,mul_assoc,hv b a h,mul_assoc]⟩

theorem exists_value (s : Sections K E U) (p : Test K U S) : ∃ v, Values s p v := by
  have h : Ideal.span (p.val '' {b | ∃ a, Fraction s b a}) ≤ multipliers s p := by
    apply Ideal.span_le.mpr
    rintro _ ⟨b,⟨a,ha⟩,rfl⟩
    exact ⟨p.val a,fun _ _ hc => cross p s ha hc⟩
  have ht : (1 : S) ∈ multipliers s p :=
    h (by rw [show Ideal.span _ = ⊤ from denominators s p]; trivial)
  obtain ⟨v,hv⟩ := ht
  exact ⟨v,fun b a ha => (hv b a ha).trans (one_mul _)⟩

theorem unique_value {s : Sections K E U} {p : Test K U S} {v w : S}
    (hv : Values s p v) (hw : Values s p w) : v = w := by
  apply sub_eq_zero.mp
  apply (denominators s p).vanish
  rintro b ⟨a,ha⟩
  exact ⟨1,by rw [pow_one,smul_eq_mul,mul_comm,sub_mul,hv b a ha,hw b a ha,sub_self]⟩

def value (s : Sections K E U) (p : Test K U S) : S := (exists_value s p).choose

theorem value_spec (s : Sections K E U) (p : Test K U S) :
    Values s p (value s p) := (exists_value s p).choose_spec

theorem natural (s : Sections K E U) (p : Test K U S) (f : S →ₐ[K] T) :
    f (value s p) = value s (push f p) := by
  apply unique_value _ (value_spec _ _)
  intro b a h
  change f (value s p) * f (p.val b) = f (p.val a)
  rw [← map_mul,value_spec s p b a h]

def asFunction (s : Sections K E U) : global (represented K U) :=
  ⟨fun _ p => value s p,fun f p => natural s p f⟩

end Sections
end
end QuotAtlas
