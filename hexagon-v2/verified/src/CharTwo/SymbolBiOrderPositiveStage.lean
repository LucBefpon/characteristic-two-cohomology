import CharTwo.SymbolBiOrderPositiveBound

/-! # Decomposing each positive stage into its Laurent summands -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open AddMonoidAlgebra
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (h : G.Reductive)

abbrev positiveColumn (m j : ℤ) : Submodule K (Untwist K G.T) :=
  G.uOrder (-j).toNat ⊓ d.tateLevel h ((m-j)/2)

def columnRead (m j : ℤ) :
    (d.positiveFamily h).space m →ₗ[K] d.positiveColumn h m j :=
  ((G.uReesCoeff j).domRestrict ((d.positiveFamily h).space m)).codRestrict _
    (fun x => ⟨G.uReesCoeff_mem j _,(d.mem_positiveFamily h m _).mp x.property j⟩)

theorem columnRead_val (m j : ℤ) (x : (d.positiveFamily h).space m) :
    (d.columnRead h m j x).val = G.uReesCoeff j x.val := rfl

theorem columnRead_outside {m j : ℤ} (hj : j ∉ Finset.Icc (-m) m)
    (x : (d.positiveFamily h).space m) : d.columnRead h m j x = 0 := by
  apply Subtype.ext
  rw [d.columnRead_val]
  exact by_contra fun hn => hj (Finset.mem_Icc.mpr (d.positiveFamily_range h x.property hn))

def columnEntry (m j : ℤ) :
    d.positiveColumn h m j →ₗ[K] (d.positiveFamily h).space m := by
  refine ((G.uReesMon j).comp (Submodule.inclusion (show
    d.positiveColumn h m j ≤ G.uOrder (-j).toNat from inf_le_left))).codRestrict _ fun x =>
    (d.mem_positiveFamily h m _).mpr (fun i => ?_)
  rw [LinearMap.comp_apply]
  by_cases hi : i = j
  · subst i
    rw [G.uReesCoeff_same]
    exact x.property.2
  rw [G.uReesCoeff_other hi]
  exact Submodule.zero_mem _

theorem columnEntry_val (m j : ℤ) (x : d.positiveColumn h m j) :
    (d.columnEntry h m j x).val = G.uReesMon j ⟨x.val,x.property.1⟩ := rfl

theorem columnRead_same (m j : ℤ) (x : d.positiveColumn h m j) :
    d.columnRead h m j (d.columnEntry h m j x) = x :=
  Subtype.ext (G.uReesCoeff_same j ⟨x.val,x.property.1⟩)

theorem columnRead_other {i j : ℤ} (hi : i ≠ j) (m : ℤ) (x : d.positiveColumn h m j) :
    d.columnRead h m i (d.columnEntry h m j x) = 0 :=
  Subtype.ext (G.uReesCoeff_other hi ⟨x.val,x.property.1⟩)

theorem column_total (m : ℤ) (x : (d.positiveFamily h).space m) :
    ∑ j ∈ Finset.Icc (-m) m, d.columnEntry h m j (d.columnRead h m j x) = x := by
  apply Subtype.ext
  apply G.uRees_ext
  intro i
  change (d.columnRead h m i _).val = (d.columnRead h m i x).val
  rw [map_sum,Finset.sum_eq_single i,d.columnRead_same]
  · intro j _ hj
    exact d.columnRead_other h hj.symm m _
  · intro hi
    rw [d.columnRead_outside h hi]

@[elab_as_elim] theorem column_induction (m : ℤ) {P : (d.positiveFamily h).space m → Prop}
    (x : (d.positiveFamily h).space m) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (entry : ∀ j y, P (d.columnEntry h m j y)) : P x := by
  rw [← d.column_total h m x]
  exact Finset.sum_induction _ _ (fun _ _ => add _ _) zero (fun _ _ => entry _ _)

def columnOne : d.positiveColumn h 0 0 :=
  ⟨1,by rw [neg_zero,Int.toNat_zero,G.uOrder_zero]; exact Submodule.mem_top,
    by rw [sub_zero,Int.zero_ediv]; exact d.W_one _⟩

theorem columnEntry_one : d.columnEntry h 0 0 (d.columnOne h) = ⟨1,(d.positiveFamily h).one⟩ := by
  apply Subtype.ext
  apply G.uReesEmbed_injective
  rw [d.columnEntry_val,G.uReesEmbed_mon,map_one,one_def]
  rfl

def columnMul {m n j k : ℤ} (x : d.positiveColumn h m j) (y : d.positiveColumn h n k) :
    d.positiveColumn h (m+n) (j+k) :=
  ⟨x.val*y.val,G.uOrder_anti (by omega : (-(j+k)).toNat ≤ (-j).toNat + (-k).toNat)
    (G.uOrder_mul x.property.1 y.property.1),
    d.W_mono _ (by omega : (m-j)/2+(n-k)/2 ≤ (m+n-(j+k))/2)
      (d.W_mul _ x.property.2 y.property.2)⟩

theorem columnEntry_mul {m n j k : ℤ} (x : d.positiveColumn h m j) (y : d.positiveColumn h n k) :
    (d.columnEntry h (m+n) (j+k) (d.columnMul h x y)).val =
      (d.columnEntry h m j x).val * (d.columnEntry h n k y).val := by
  apply G.uReesEmbed_injective
  rw [map_mul,d.columnEntry_val,d.columnEntry_val,d.columnEntry_val,
    G.uReesEmbed_mon,G.uReesEmbed_mon,G.uReesEmbed_mon,single_mul_single]
  rfl

end CharTwo.AffineGroup.Flag.Data
