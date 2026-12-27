import PhaseTwo.ChartPaths
import PhaseTwo.RepOpenLabel

/-!
# Positive outer motions at an open normalizer

At an open label each exchanged pair has exactly one positive member.
Using this member makes the K-points of both polynomial motions lie
in the positive Borel. This allows identification of the residual
label by the open Borel orbit.
-/
namespace PhaseTwo.Chart
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open PhaseTwo.Multiplicity PhaseTwo.Rep PhaseTwo.Residual
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B R D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra K D] {G : AffineGroup K A} {N : AffineGroup K B}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.Orbit
variable [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}

open Polynomial

theorem upper_axes (red : G.Reductive) (d : F.Data) {i : F.P} (hi : i ∈ d.signedRoots) :
    ∃ p : F.Parameter i, p.vector ≠ 0 ∧ (i ∈ d.roots → ∀ t, p.u t ∈ F.plus) := by
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let r := rank.lines hd
  rcases (d.mem_signedRoots _).mp hi with h|h
  · exact ⟨_,r.upper_ne i h,fun _ t => (r.positive i h t).1⟩
  have hne : ∃ p : F.Parameter i, p.vector ≠ 0 := by
    have he : ∃ p : F.Parameter (- -i), p.vector ≠ 0 := ⟨_,r.lower_ne _ h⟩
    rwa [neg_neg] at he
  obtain ⟨p,hp⟩ := hne
  exact ⟨p,hp,fun h' => (rank.support.signed.asymmetric h' h).elim⟩

theorem axes_of_signs (red : G.Reductive) (d : F.Data) (h : Anti F w n hs)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (hsg : ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots) :
    ∃ u : Motion G (movedOrbits d w), Inside u F.plus ∧
      Function.Bijective (joined u (Hull.incl (transverse (subtorus F.T hs))) n) := by
  let := red.domain
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  let q := rank.rootGroups hr
  have hq : q.RootSpaces := rank.spaces hr
  have hw := weyl_of_normalizer red d hn (inv_eq_of_mul_eq_one_right (by rwa [← sq]))
  let I := ↥(movedOrbits d w)
  choose p hp hpu using fun i : I => upper_axes red d (moved_signed i)
  let P : I → Prop := fun i => i.val ∈ d.roots
  let v (i : I) := (p i).vector
  let u (i : I) := if P i then (p i).path else (p i).moved n
  have hv (i : I) (t : K) :
      Point.extend (Polynomial.aeval (term 0 t)) (u i) = step (t • switched n v P i) := by
    by_cases h : P i
    · simpa only [u,v,switched,ite_eq_left h] using first_path (p i) t
    simpa only [u,v,switched,ite_eq_right h] using moved_path n (p i) t
  have hu (i : I) (x : K) : Point.specializeAt x (u i) ∈ F.plus := by
    by_cases h : P i
    · rw [show u i = _ from ite_eq_left h,(p i).path_at]
      exact hpu i h _
    have hneg := ((d.mem_signedRoots _).mp (moved_signed i)).resolve_left h
    have hwneg : w i.val ∈ d.roots := by
      have hh := hsg _ hneg
      rw [map_neg,neg_neg] at hh
      exact hh.resolve_left (fun he => moved_ne i (neg_injective he))
    rw [show u i = _ from ite_eq_right h,(p i).moved_at]
    exact moved_positive hq (p i) hn hwneg x
  obtain ⟨b,hb,hb'⟩ := paths F.plus (switched n v P) u hv hu
  obtain ⟨a,ha⟩ := word p
  have ht : Function.Bijective (joined a (Hull.incl (transverse (subtorus F.T hs))) n) :=
    ⟨joined_injective h hw hn (fun i => (p i).vector_weight) hp ha,
      joined_surjective red h hw hn (fun i => (p i).vector_weight) hp ha⟩
  exact ⟨b,hb',switch_bijective hi v P ha hb ht⟩

theorem upper_complement (red : G.Reductive) (d : F.Data) (h : Anti F w n hs)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (ho : OpenAt F n) :
    ∃ u : Motion G (movedOrbits d w), Inside u F.plus ∧
      Function.Bijective (joined u (Hull.incl (transverse (subtorus F.T hs))) n) :=
  axes_of_signs red d h hn hi (open_label red d hi hn (open_cell_self ho)).2.2

end
end PhaseTwo.Chart
