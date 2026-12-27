import PhaseTwo.ManuscriptOrbitCharacterTangent
import CharTwo.SymbolTorusConjugateFamily

/-!
# The character test in §10.1

At a regular element of the fixed torus the conjugates of the
connected kernel have surjective differential in the centralizer.
Connectedness gives density, hence the character is trivial.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration CharTwo.AstraSprint.Orbit
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {n : G.Point K}
    {w : F.P ≃ₗ[ℤ] F.P} {a : A} {i : F.P} {v : G.lie}

open Character

theorem character_test (red : G.Reductive) (d : F.Data)
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (ho : OpenAt F n) (a : A)
    (hm : ∀ g ∈ Subgroup.centralizer ({n} : Set (G.Point K)),
      ∀ h ∈ Subgroup.centralizer ({n} : Set (G.Point K)), (g*h).eval a = g.eval a * h.eval a)
    (ht : ∀ t ∈ fixed_torus F n, t.eval a = 1) :
    ∀ g ∈ Subgroup.centralizer ({n} : Set (G.Point K)), g.eval a = 1 := by
  let h : Test F n a := ⟨hm,ht⟩
  obtain ⟨s,π,hs,hπ,he⟩ := fixed_quotient hn (action_involutive hn ((invol_iff _).mp hi))
  let T := subtorus F.T hs
  have hl : T.τ.range ≤ H n := he.symm ▸ (show fixed_torus F n ≤ H n from inf_le_right)
  have hc := open_centralizer_connected red d hn ((invol_iff _).mp hi) ho
  obtain ⟨b,⟨u,hu⟩,hb⟩ := T.regular_test
  have hr := (hb u hu).tangent (Hull.centralizer_closed _) hc hl
  have hd : HitsTangent (H n) (neutral h.kernel) (T.τ u) := by
    intro v hv
    obtain ⟨w,hw,y,hy,heq⟩ := hr v hv
    exact ⟨w,hw,y,h.tangent red d hn hi ho hπ he hy,heq⟩
  have hu' : T.τ u ∈ neutral h.kernel := h.torus_le he (he ▸ (show T.τ u ∈ T.τ.range from ⟨u,rfl⟩))
  have hz : ∀ g ∈ conjugatePatch (H n) (neutral h.kernel) b, g.eval (a-1) = 0 := by
    rintro _ ⟨g,hg,y,⟨hy,_⟩,rfl⟩
    have hg' := (H n).inv_mem hg
    rw [map_sub,map_one,h.mul _ ((H n).mul_mem hg' (h.le hy)) _ hg,h.mul _ hg' _ (h.le hy),
      h.on_kernel hy,mul_one,← h.mul _ hg' _ hg,inv_mul_cancel,h.one,sub_self]
  intro g hg
  have ha := conjugatePatch_dense red.smooth hc (neutral_connected h.kernel) h.le hu' hu hd hz g hg
  rwa [map_sub,map_one,sub_eq_zero] at ha

end PhaseTwo.ManuscriptOrbit
