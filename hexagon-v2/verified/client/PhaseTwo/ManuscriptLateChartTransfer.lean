import PhaseTwo.ManuscriptLateAtOne
import PhaseTwo.ManuscriptLateChart
import PhaseTwo.ManuscriptLateCentralDescent
import PhaseTwo.ResidualProductConjugate
import PhaseTwo.GroupModels

/-! # Theorem 12.6, transfer through the group chart

Nonreducedness of the original involution scheme of the semisimple
simply connected middle group forces nonreducedness in the ambient
group. This is the local calculation in the exceptional cases.
-/
namespace PhaseTwo.ManuscriptLate
noncomputable section
open CharTwo CharTwo.AffineGroup
open PhaseTwo.Chart PhaseTwo.Residual PhaseTwo.Rep PhaseTwo.DerivedCover
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {N : AffineGroup K B}
    {j : N.Hom G} {n : G.Point K} {θ : N.Hom N} {H : Subgroup (N.Point K)}
    {r : ℕ} {T : N.Torus r} {ι : Type} {u : Motion G ι}

theorem factor_two [Infinite K] (h : Factors H T θ) (s : N.separating)
    {R : Type} [CommRing R] [Algebra K R] (c : (Hull.scheme H).Point R)
    (hc : (h.map s).point c = 1) : c^2 = 1 := by
  obtain ⟨t,ht⟩ := (fibre s h.central ((Hull.incl H).point c)).mp hc
  have he := h.inverse_test t
  rw [ht,h.fixed_test] at he
  apply Hull.point_inj H
  rw [map_pow,map_one,invol_iff]
  exact he.symm

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem reduced_middle [Algebra.FiniteType K B] [Finite ι]
    (red : N.Reductive) (hi : n^2 = 1)
    (hθ : j.comp θ = (conjugate n).comp j) (h : Factors H T θ)
    (ht : Function.Bijective (joined u j n))
    (hm : Semisimple (Hull.scheme H)) (hc : SimplyConnected (Hull.scheme H))
    (hr : IsReduced (A ⧸ Inversion.equations G.σ)) :
    IsReduced (Hull.Coord H ⧸ Inversion.equations (Hull.scheme H).σ) := by
  let s := N.separating_of_smooth red.smooth
  let := h.target_finite red
  apply reduced_of_jets hm.reductive
  intro R _ _ z hz x hx h₀
  apply onLocus_preimage hm hc (h.central_isogeny red) (h.bijective s) (factor_two h s)
  exact chart_jet red hi hθ h ht hr hz (h.fixed_test x)
    (by rw [← map_pow,hx,map_one]) (by
      change (Hull.incl H).point (Point.extend z x) = 1
      rw [h₀,map_one])

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.Orbit

variable {F : G.Flag} {w : F.P ≃ₗ[ℤ] F.P} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}

theorem normalizer_reduced (red : G.Reductive) (d : F.Data) (h : Anti F w n hs)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (hr : IsReduced (A ⧸ Inversion.equations G.σ)) :
    let T := subtorus F.T hs
    let J := transverse T
    ∃ θ : (Hull.scheme J).Hom (Hull.scheme J),
      (Hull.incl J).comp θ = (conjugate n).comp (Hull.incl J) ∧
      Factors (fixed θ) (inner T) θ ∧
      (Semisimple (Hull.scheme (fixed θ)) → SimplyConnected (Hull.scheme (fixed θ)) →
        IsReduced (Hull.Coord (fixed θ) ⧸ Inversion.equations (Hull.scheme (fixed θ)).σ)) := by
  intro T J
  obtain ⟨redN,_,_,θ,hθ,hf⟩ := h.realize red d hn hi
  obtain ⟨u,hu⟩ := complement red d h hn ((invol_iff n).mp hi)
  exact ⟨θ,hθ,hf,fun hm hc => reduced_middle redN hi hθ hf hu hm hc hr⟩

end
end PhaseTwo.ManuscriptLate
