import CharTwo.SymbolIndexTransport
import CharTwo.SymbolIndexInduced
import CharTwo.SymbolIndexWeights
import CharTwo.SymbolIndexReductive

/-!
# Theorem B at a prescribed maximal torus and positive Borel

The additional opposite Borel exists uniquely. For every datum the
original conclusions hold together with the componentwise interpretation
of the cascade, the simple-root convention for dominance, and the full
regular transformation law for induction.
-/

namespace CharTwo.AffineGroup
open CharTwo.Lattice Flag.Data
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [IsAlgClosed K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {r : ℕ}

theorem Torus.verified_weights (T : G.Torus r) (red : G.Reductive) (ht : T.Maximal)
    {B : Subgroup (G.Point K)} (hb : G.Borel B) (htb : T.τ.range ≤ B) :
    ∃! C : Subgroup (G.Point K), ∃ (hc : G.Borel C) (he : B ⊓ C = T.τ.range),
      let F : G.Flag := ⟨r,T,ht,B,C,hb,hc,he⟩
      Nonempty F.Data ∧ ∀ d : F.Data, d.TheoremBAt red.smooth ∧
        (∀ S, d.ComponentCascade d.roots S ↔ S = d.cascade) ∧
        (∀ i, d.Dominant i ↔ ∀ b ∈ simpleRoots d.roots, 0 ≤ Lattice.pair i (d.coroot b)) ∧
        (∀ i (f : G.Point K → K), f ∈ d.nabla i ↔ G.Regular f ∧
          ∀ (g : G.Point K) (b : F.minus),
            f (g*b.val⁻¹) = (d.oppositeCharacter red i b : K)*f g) := by
  obtain ⟨C,⟨hc,he⟩,hu⟩ := T.existsUnique_opposite red ht hb htb
  let F : G.Flag := ⟨r,T,ht,B,C,hb,hc,he⟩
  refine ⟨C,⟨hc,he,F.data_exists red,fun d => ?_⟩,?_⟩
  · exact ⟨CharTwo.theoremB K G red F d,d.kostant_iff red,d.dominant_iff_simple red,
      fun i _ => d.nabla_iff_borel red i⟩
  · rintro D ⟨hd,hde,_⟩
    exact hu D ⟨hd,hde⟩

end
end CharTwo.AffineGroup

open CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
#print axioms CharTwo.AffineGroup.smooth_iff_lifts_nilpotents
#print axioms CharTwo.AffineGroup.two_power_iff_nilpotent
#print axioms CharTwo.AffineGroup.geometric_linear
#print axioms CharTwo.AffineGroup.unipotent_iff_matrix
#print axioms CharTwo.AffineGroup.reductive_iff_matrix
#print axioms Torus.laurent_map
#print axioms Torus.cochar_regular
#print axioms Torus.cocharacters
#print axioms Coroot.unique
#print axioms Subsystem.indecomposable
#print axioms component_maximal
#print axioms Subsystem.unique_greatest
#print axioms Subsystem.highest_simple
#print axioms Subsystem.cascade_iff
#print axioms ComponentCascade.unique
#print axioms kostant_iff
#print axioms roots_eq
#print axioms coroot_eq
#print axioms w₀_eq
#print axioms cascade_eq
#print axioms η_eq
#print axioms twiceRho_eq
#print axioms Γ_eq
#print axioms Λ_eq
#print axioms D_eq
#print axioms degree_eq
#print axioms height_eq
#print axioms W_eq
#print axioms Longest.unique
#print axioms halves
#print axioms radicals
#print axioms Torus.existsUnique_opposite
#print axioms Torus.projection_function
#print axioms Torus.projection_kernel
#print axioms oppositeCharacter_regular
#print axioms oppositeCharacter_unique
#print axioms nabla_iff_borel
#print axioms signed_roots
#print axioms positive_roots
#print axioms negative_roots
#print axioms dominant_iff_simple
#print axioms simple_height
#print axioms longest_iff_signs
#print axioms W_greatest
#print axioms untwist_weight_space
#print axioms even_weight
#print axioms untwist_height
#print axioms ChartChange.exists_of_subgroups
#print axioms ChartChange.unique
#print axioms ChartChange.coroot
#print axioms ChartChange.cascade
#print axioms ChartChange.η
#print axioms ChartChange.longest
#print axioms ChartChange.gamma
#print axioms ChartChange.lambda
#print axioms ChartChange.D
#print axioms ChartChange.degree
#print axioms ChartChange.height
#print axioms ChartChange.W
#print axioms ChartChange.nabla
#print axioms Torus.verified_weights
