import PhaseTwo.ABComplementDetect

/-! # Replacing a cocharacter by an odd generator and by an embedded torus -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}


variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem cyclic_test (T : G.Torus r) (η : Lattice r) :
    ∃ (n : ℕ) (z : Kˣ), Odd n ∧ (loop T η z)^n = 1 ∧
      ∀ x : G.Point K, (loop T η z) * x = x * (loop T η z) ↔ Fixed T η x := by
  obtain ⟨E,hE⟩ := finite_detection T
  obtain ⟨n,z,hn,hz,he⟩ := odd_test K (E.image (fun i => pair i η))
  refine ⟨n,z,hn,by rw [← map_pow,hz,map_one],fun x => ⟨fun h w => ?_,fun h => h z⟩⟩
  apply (hE x (cocharacter η w)).mpr
  intro i hi ha
  have ht := (hE x (cocharacter η z)).mp h i hi ha
  rw [character_pair] at ht ⊢
  by_cases hp : pair i η = 0
  · rw [hp,zpow_zero]
  exact (he _ (Finset.mem_image.mpr ⟨_,hi,rfl⟩) hp ht).elim

open PhaseTwo.Rep

omit [CharP K 2] in
theorem torus_test (T : G.Torus r) (η : Lattice r) :
    ∃ (s : ℕ) (D : G.Torus s), ∀ x : G.Point K,
      x ∈ Subgroup.centralizer (D.τ.range : Set (G.Point K)) ↔ Fixed T η x := by
  obtain ⟨s,π,hπ,he⟩ := pairing_quotient η
  obtain ⟨E,hE⟩ := finite_detection T
  refine ⟨s,subtorus T hπ,fun x => ?_⟩
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro h z
    apply (hE x (cocharacter η z)).mpr
    intro i hi ha
    have hh (t : TorusPoints K s) : character (π i) t = 1 := by
      rw [← character_pull]
      exact ha.trivial (h _ ⟨t,subtorus_at T hπ t⟩)
    have h0 : π i = 0 := by
      by_contra hn
      obtain ⟨t,ht⟩ := Lattice.separate (K := K) hn
      exact ht ((hh t).trans (character_zero t).symm)
    rw [character_pair,(he i).mp h0,zpow_zero]
  rintro h _ ⟨t,rfl⟩
  rw [subtorus_at,hE]
  intro i _ ha
  have hi : pair i η = 0 := Lattice.powers_separate (K := K) fun z => by
    rw [← character_pair]
    exact ha.trivial (h z)
  rw [character_pull,(he i).mpr hi,character_zero]

end
end PhaseTwo.ABComplement
