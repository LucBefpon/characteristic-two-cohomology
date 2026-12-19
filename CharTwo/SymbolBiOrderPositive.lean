import CharTwo.SymbolBiOrderLaurent

/-! # A positive height filtration on the extended Tate Rees algebra

The Laurent exponent j contributes j and the height filtration contributes
twice the height. The coefficient at exponent j has order at least -j.
-/

noncomputable section
namespace CharTwo.AffineGroup
open AddMonoidAlgebra
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] (G : AffineGroup K A)

def uReesEmbed : Untwist K G.tateRees →+* AddMonoidAlgebra (Untwist K G.T) ℤ := (mapRingHom ℤ (Untwist.of K G.T).toRingHom).comp
    (G.tateRees.val.toRingHom.comp (Untwist.of K G.tateRees).symm.toRingHom)

theorem uReesEmbed_coeff (x : Untwist K G.tateRees) (j : ℤ) :
    (G.uReesEmbed x).coeff j = G.uReesCoeff j x :=
  coeff_mapRingHom (Untwist.of K G.T).toRingHom x.val.val j

theorem uReesEmbed_mon (j : ℤ) (x : G.uOrder (-j).toNat) :
    G.uReesEmbed (G.uReesMon j x) = single j x.val :=
  mapRingHom_single (Untwist.of K G.T).toRingHom j x.val.val

theorem uReesEmbed_injective : Function.Injective G.uReesEmbed := by
  intro x y h
  apply G.uRees_ext
  intro j
  rw [← G.uReesEmbed_coeff,← G.uReesEmbed_coeff,h]

namespace Flag.Data
variable [IsAlgClosed K] [Algebra.FiniteType K A] {G} {F : G.Flag} (d : F.Data) (h : G.Reductive)

def positiveSpace (m : ℤ) : Submodule K (Untwist K G.tateRees) :=
  ⨅ j : ℤ, (d.tateLevel h ((m - j) / 2)).comap (G.uReesCoeff j)

theorem mem_positiveSpace (m : ℤ) (x : Untwist K G.tateRees) :
    x ∈ d.positiveSpace h m ↔ ∀ j, G.uReesCoeff j x ∈ d.tateLevel h ((m-j)/2) :=
  Submodule.mem_iInf _

theorem positiveSpace_mul {m n : ℤ} {x y : Untwist K G.tateRees}
    (hx : x ∈ d.positiveSpace h m) (hy : y ∈ d.positiveSpace h n) :
    x*y ∈ d.positiveSpace h (m+n) := by
  rw [d.mem_positiveSpace] at hx hy ⊢
  intro k
  rw [← G.uReesEmbed_coeff,map_mul]
  refine IndexedAlgebra.mul_mem
    (fun i : ℤ => d.tateLevel h ((m-i)/2)) (fun i : ℤ => d.tateLevel h ((n-i)/2))
    (fun i : ℤ => d.tateLevel h ((m+n-i)/2)) (a := G.uReesEmbed x) (b := G.uReesEmbed y)
    ?_ (fun i => by rw [G.uReesEmbed_coeff]; exact hx i)
    (fun i => by rw [G.uReesEmbed_coeff]; exact hy i) k
  intro i j a b ha hb
  exact d.W_mono _ (by omega : (m-i)/2 + (n-j)/2 ≤ (m+n-(i+j))/2) (d.W_mul _ ha hb)

def positiveFamily : Increasing K (Untwist K G.tateRees) where
  space := d.positiveSpace h
  one := by
    rw [d.mem_positiveSpace]
    intro j
    rw [← G.uReesEmbed_coeff,map_one,one_def,coeff_single]
    by_cases hj : j = 0
    · subst j
      rw [Finsupp.single_eq_same,sub_zero,Int.zero_ediv]
      exact d.W_one _
    rw [Finsupp.single_eq_of_ne hj]
    exact Submodule.zero_mem _
  mul := d.positiveSpace_mul h
  mono := by
    intro m n hmn x hx
    rw [d.mem_positiveSpace] at hx ⊢
    exact fun j => d.W_mono _ (by omega : (m-j)/2 ≤ (n-j)/2) (hx j)
  exhaustive x := by
    choose r hr using fun j : ℤ => d.W_exhaustive (G.tateUntwist h.smooth).rep (G.uReesCoeff j x)
    obtain ⟨m,hm⟩ := ((G.uReesEmbed x).coeff.support.image (fun j => j + 2*r j)).exists_le
    refine ⟨m,(d.mem_positiveSpace h m x).mpr fun j => ?_⟩
    by_cases hj : j ∈ (G.uReesEmbed x).coeff.support
    · have hle := hm (j + 2*r j) (Finset.mem_image_of_mem _ hj)
      exact d.W_mono _ (by omega : r j ≤ (m-j)/2) (hr j)
    rw [← G.uReesEmbed_coeff,Finsupp.notMem_support_iff.mp hj]
    exact Submodule.zero_mem _

theorem mem_positiveFamily (m : ℤ) (x : Untwist K G.tateRees) :
    x ∈ (d.positiveFamily h).space m ↔
      ∀ j, G.uReesCoeff j x ∈ d.tateLevel h ((m-j)/2) := d.mem_positiveSpace h m x

theorem positiveFamily_stable (m : ℤ) :
    Symbol.Weights.Stable (G.familyUntwist h.smooth).rep.onPoints
      ((d.positiveFamily h).space m) := by
  intro g x hx
  rw [d.mem_positiveFamily] at hx ⊢
  intro j
  rw [AlgebraAction.act_rep,G.familyUntwist_coeff]
  exact d.W_act _ (hx j) g

theorem positiveFamily_subrep (m : ℤ) :
    ∃ X : G.Representation ((d.positiveFamily h).space m),
      Representation.TestMap X (G.familyUntwist h.smooth).rep
        ((d.positiveFamily h).space m).subtype := by
  obtain ⟨X,_,hf,_⟩ := Representation.stable_rep
    (G.separating_of_smooth h.smooth) (d.positiveFamily_stable h m)
  exact ⟨X,hf⟩

end Flag.Data
end CharTwo.AffineGroup
