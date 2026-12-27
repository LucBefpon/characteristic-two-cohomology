import PhaseTwo.ManuscriptSteinbergSeparable

/-! # An infinite subfield detects adjoint weights -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

theorem weight_of_subfield [IsAlgClosed K] [Algebra.FiniteType K A] (T : G.Torus r)
    (D : Subfield K) [Infinite D] {a : Lattice r} {v : G.lie}
    (h : ∀ t : TorusPoints K r, (∀ i, ((t i : Kˣ) : K) ∈ D) →
      localAd (T.τ t) v = (character a t : K) • v) : T.Weight a v := by
  obtain ⟨S,w,hw,he⟩ := ad_expansion T v
  have ht (i) (hi : i ∈ S) : i = a := by
    by_contra hn
    obtain ⟨s,hs⟩ := Lattice.separate (K := D) hn
    let j := Units.map D.subtype.toMonoidHom
    let t : TorusPoints K r := fun k => j (s k)
    have hc (b : Lattice r) : j (character b s) = character b t := by
      simp only [character,map_prod,map_zpow,t]
    have hh := h t (fun k => (s k).val.property)
    have hm : ∑ b ∈ S, (character b t : K) • w b = ∑ b ∈ S, (character a t : K) • w b := by
      rw [← he,map_sum,Finset.smul_sum] at hh
      refine Eq.trans ?_ hh
      exact Finset.sum_congr rfl fun b hb => ((hw b hb).1 t).symm
    have eq : (character i t : K) • w i = (character a t : K) • w i := by
      apply coefficient_eq (K := K) S (fun b => (character b t : K) • w b)
        (fun b => (character a t : K) • w b) _ i hi
      intro u
      have e := congrArg (localAd (T.τ u)) hm
      rw [map_sum,map_sum] at e
      refine Eq.trans (Finset.sum_congr rfl ?_) (e.trans (Finset.sum_congr rfl ?_))
      · intro b hb
        rw [map_smul,(hw b hb).1 u,smul_comm]
      intro b hb
      rw [map_smul,(hw b hb).1 u,smul_comm]
    have hh' := smul_left_injective K (hw i hi).2 eq
    apply hs
    apply Units.ext
    apply Subtype.ext
    change (j (character i s) : K) = (j (character a s) : K)
    rwa [hc,hc]
  intro t
  rw [←he,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(hw i hi).1 t,ht i hi]

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
