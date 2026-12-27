import PhaseTwo.ManuscriptOrbitDoubleFiltration
import PhaseTwo.COrderAction
import CharTwo.SymbolBiOrderReesAction

/-!
# Intrinsic height on the untwisted extended Rees algebra

The coefficient action defines a rational algebra action, and membership
in the height submodule is equivalent to the coefficientwise test.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Double

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.FamilyFields
open CharTwo.Extension.TangentAndRees CharTwo.Extension.ConstantRees
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Clauses
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S]

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {J : Finset F.P} {red : G.Reductive} {x : Null G}

open _root_.PhaseTwo.Rep

open CharTwo.AffineGroup.AlgebraAction

variable {e : lieRing red x ≃ₐ[K] groupRing red x} (he : RestrictedSplitting red x e)

abbrev family (e : lieRing red x ≃ₐ[K] groupRing red x) :=
  Family.Rees K ((internal red x).inducedFilt (twistEquiv e))

include he in
theorem stable :
    (Family.filtration K ((internal red x).inducedFilt (twistEquiv e))).toIndexedAlgebra.ComponentStable
      (group red x) := by
  intro i b hb u
  refine Representation.stable_of_points (G.separating_of_smooth red.smooth) _ _ ?_ hb u
  intro g a ha
  rw [act_rep]
  unfold group firstUntwist
  rw [untwist_act,← act_rep]
  exact (inverse_order he (-i).toNat _).mpr (order_stable red x _ _
    ((inverse_order he (-i).toNat _).mp ha) (G.pointDual g))

def action : G.AlgebraAction (family e) := (stable he).action

def coeff (e : lieRing red x ≃ₐ[K] groupRing red x) (i : ℤ) :
    family e →ₗ[K] Untwist K (groupRing red x) :=
  let W := Family.filtration K ((internal red x).inducedFilt (twistEquiv e))
  (W.space i).subtype.comp (W.toIndexedAlgebra.component i)

theorem act_coeff (g : G.Point K) (p : family e) (i : ℤ) :
    coeff e i ((action he).rep.onPoints g p) = (group red x).rep.onPoints g (coeff e i p) :=
  (stable he).action_coeff (G.pointDual g) p i

theorem intrinsic (d : F.Data) (m : ℕ) :
    (stages red d x).reesHeight (twistEquiv e) m = d.W (action he).rep m := by
  apply le_antisymm
  · apply d.W_maximal
    · intro g p hp
      rw [family_height he] at hp ⊢
      intro j
      change coeff e j ((action he).rep.onPoints g p) ∈ _
      rw [act_coeff,act_rep]
      exact d.W_act (group red x) (hp j) g
    intro a p hp hw hn
    obtain ⟨j,hj⟩ : ∃ j : ℤ, coeff e j p ≠ 0 := by
      by_contra! hall
      exact hn (Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext hall)))
    have hcw : coeff e j p ∈ d.weight (group red x).rep a := by
      rw [d.weights.mem_eig] at hw ⊢
      intro t ht
      rw [← act_coeff he,hw t ht,map_smul]
    exact d.W_weight (group red x).rep ((family_height he d m p).mp hp j) hcw hj
  intro p hp
  apply (family_height he d m p).mpr
  intro i
  exact (d.split (action he).rep).level_map (d.split (group red x).rep) (coeff e i)
    (fun g y => act_coeff he g y i) hp

theorem double_iff (d : F.Data) (p : Polynomial (family e)) :
    p ∈ (stages red d x).doubleRees (twistEquiv e) ↔
    ∀ m : ℕ, p.coeff m ∈ d.W (action he).rep m := by
  exact forall_congr' fun m => by rw [← intrinsic he d m]

end PhaseTwo.ManuscriptOrbit.Double
