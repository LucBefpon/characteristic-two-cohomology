import CharTwo.SymbolBiOrderPositive
import CharTwo.BarGradedHeightZero
import Mathlib.Data.Int.Interval

/-! # Sharp exponent bounds, connectedness and finite positive stages -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open AddMonoidAlgebra
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (h : G.Reductive)

/-- Every nonzero element of height at most m has order at most m. -/
theorem order_le_level {m q : ℤ} {x : Untwist K G.T} (hn : x ≠ 0)
    (hm : x ∈ d.tateLevel h m) (hq : x ∈ G.uOrder q.toNat) : q ≤ m := by
  let e := d.tateRows h
  obtain ⟨r,hr,hp⟩ := e.exists_height hn
  have hle : r ≤ m := le_of_not_gt fun hz => hp (d.W_mono _ (by omega : m ≤ r-1) hm)
  obtain ⟨i,hi⟩ := e.readAt_nonzero r ⟨x,hr⟩ hp
  have hb := e.order_bound h ⟨x,hr⟩ hq hi
  have ht := e.readAt_height hi
  have hd := d.degree_le_height i
  omega

theorem positiveFamily_range {m j : ℤ} {x : Untwist K G.tateRees}
    (hx : x ∈ (d.positiveFamily h).space m) (hn : G.uReesCoeff j x ≠ 0) :
    -m ≤ j ∧ j ≤ m := by
  have hm := (d.mem_positiveFamily h m x).mp hx j
  have hb := d.order_le_level h (q := -j) hn hm (G.uReesCoeff_mem j x)
  have ht : 0 ≤ (m-j)/2 := le_of_not_gt fun hz => hn <|
    (Submodule.mem_bot K).mp ((d.tateRows h).W_negative hz ▸ hm)
  omega

theorem positiveFamily_negative {m : ℤ} (hm : m < 0) :
    (d.positiveFamily h).space m = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  apply (Submodule.mem_bot K).mpr
  apply G.uRees_ext
  intro j
  rw [map_zero]
  by_contra hn
  have := d.positiveFamily_range h hx hn
  omega

theorem positiveFamily_zero_iff (x : Untwist K G.tateRees) :
    x ∈ (d.positiveFamily h).space 0 ↔ ∃ c : K, algebraMap K _ c = x := by
  constructor
  · intro hx
    have hm := (d.mem_positiveFamily h 0 x).mp hx 0
    rw [sub_zero,Int.zero_ediv] at hm
    let := d.cartan_domain h
    obtain ⟨c,hc⟩ := ((d.tateRows h).W_zero_iff (d.orderLabels h)
      ((d.ext_character h).finite_sections 0) _).mp hm
    refine ⟨c,G.uRees_ext (fun j => ?_)⟩
    rw [Algebra.algebraMap_eq_smul_one,map_smul,← G.uReesEmbed_coeff,map_one,one_def,coeff_single]
    by_cases hj : j = 0
    · subst j
      rw [Finsupp.single_eq_same,← Algebra.algebraMap_eq_smul_one]
      exact hc
    rw [Finsupp.single_eq_of_ne hj,smul_zero]
    symm
    by_contra hn
    have := d.positiveFamily_range h hx hn
    omega
  · rintro ⟨c,rfl⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (d.positiveFamily h).one

def positiveFamilyRead (m : ℤ) : (d.positiveFamily h).space m →ₗ[K]
    (Finset.Icc (-m) m → d.tateLevel h m) := by
  refine LinearMap.pi (fun j =>
    ((G.uReesCoeff j.val).domRestrict ((d.positiveFamily h).space m)).codRestrict _ (fun x => ?_))
  have hj := Finset.mem_Icc.mp j.property
  exact d.W_mono _ (by omega : (m-j.val)/2 ≤ m)
    ((d.mem_positiveFamily h m x.val).mp x.property j.val)

theorem positiveFamilyRead_injective (m : ℤ) : Function.Injective (d.positiveFamilyRead h m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Subtype.ext
  apply G.uRees_ext
  intro j
  change G.uReesCoeff j x.val = G.uReesCoeff j 0
  rw [map_zero]
  by_contra hn
  let i : Finset.Icc (-m) m := ⟨j,Finset.mem_Icc.mpr (d.positiveFamily_range h x.property hn)⟩
  exact hn (congrArg Subtype.val (congrFun hx i))

theorem positiveFamily_finite (m : ℤ) : Module.Finite K ((d.positiveFamily h).space m) := by
  let : Module.Finite K (d.tateLevel h m) := (d.bifiltration_size h m).1
  exact FiniteDimensional.of_injective (K := K) (V := (d.positiveFamily h).space m)
    (V₂ := Finset.Icc (-m) m → d.tateLevel h m) (d.positiveFamilyRead h m) (d.positiveFamilyRead_injective h m)

end CharTwo.AffineGroup.Flag.Data
