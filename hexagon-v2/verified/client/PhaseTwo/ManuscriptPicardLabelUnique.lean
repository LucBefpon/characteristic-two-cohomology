import PhaseTwo.ManuscriptPicardLabelRoots

/-!
# Corollary 10.3, uniqueness of the label on the covering torus

The character pullback need not be surjective. Its image contains
the entire root lattice, of finite index upstairs. Hence the prescribed
downstairs action determines at most one integral lift.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Labels

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.Derived _root_.PhaseTwo.Rep
open _root_.PhaseTwo.Orbit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 180000

variable {K A C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
    {Y : AffineGroup K A} {G : AffineGroup K C} {ρ : Y.Hom (Der G)}
    {F : Y.Flag} {H : G.Flag} {d : H.Data}

open CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.Residual
variable {j : H.P →ₗ[ℤ] F.P} {w : H.P ≃ₗ[ℤ] H.P} {u v : F.P ≃ₗ[ℤ] F.P}

theorem Aligned.unique (h : Aligned ρ F H) (red : G.Reductive) (hρ : SchemeCover ρ)
    (hp : Placed H j (project ρ) F.T) (d : H.Data) (q : F.Data)
    (hu : ∀ a, j (w a) = u (j a)) (hv : ∀ a, j (w a) = v (j a)) :
    u = v := by
  have hr (i : Node q) : u i.val = v i.val := by
    obtain ⟨a,_,ha⟩ := h.root hρ hp d q (node_root i)
    rw [← ha,← hu,← hv]
  have hf := isogeny_perfect hρ.reductive hρ.isogeny (hull_perfect red)
  have hi := restriction_injective hρ.reductive hf q
  obtain ⟨n,hn,hk⟩ := root_multiple_pos hi (root_structure K Y hρ.reductive F q).1.support
  apply LinearEquiv.ext
  intro b
  apply smul_right_injective F.P (show (n : ℤ) ≠ 0 by omega)
  obtain ⟨z,hz⟩ := hk b
  change (n : ℤ) • u b = (n : ℤ) • v b
  rw [← map_smul,← map_smul,← hz,CharTwo.PhaseTwo.AC.rootSum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,hr]


end PhaseTwo.ManuscriptPicard.Labels
