import PhaseTwo.DLeviComparison
import PhaseTwo.DLeviWeights

/-! # Inclusion of maximal-rank reductive subgroup schemes iff inclusion of signed root sets -/

namespace PhaseTwo.DLevi
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity CharTwo.AstraSprint.Levi
open LeviCheck.Position
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A B C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B] {L : AffineGroup K B}
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C] {M : AffineGroup K C}
    {F : G.Flag} {J : L.Flag} {P : M.Flag} {d : F.Data} {a : J.Data} {b : P.Data}
    {ι : L.Hom G} {μ : M.Hom G} {e : J.P ≃ₗ[ℤ] F.P} {f : P.P ≃ₗ[ℤ] F.P}


theorem roots_le_iff (red : G.Reductive) (d : F.Data) (redL : L.Reductive)
    (redM : M.Reductive) (hι : ι.ClosedImmersion) (hμ : μ.ClosedImmersion)
    (hi : Matches ι e) (hj : Matches μ f) (a : J.Data) (b : P.Data) :
    roots a e ⊆ roots b f ↔ (ι.point (R := K)).range ≤ (μ.point (R := K)).range := by
  constructor
  · intro h
    refine range_le (d := d) (a := a) (b := b) red redL redM hi hj hμ (fun α hα => ?_)
    have hh : e α ∈ roots a e := by
      change e.symm (e α) ∈ a.signedRoots
      rwa [e.symm_apply_apply]
    exact ⟨roots_subset red redL hι hi d a hh,h hh⟩
  intro h β hβ
  obtain ⟨hn,v,hv,hnv,hw⟩ := (roots_iff redL hι hi a β).mp hβ
  exact (roots_iff redM hμ hj b β).mpr ⟨hn,v,lie_mono h hv,hnv,hw⟩

omit [Algebra.FiniteType K A] in
theorem scheme_le (redL : L.Reductive) (redM : M.Reductive)
    (hι : ι.ClosedImmersion) (hμ : μ.ClosedImmersion)
    (h : (ι.point (R := K)).range ≤ (μ.point (R := K)).range)
    (R : Type) [CommRing R] [Algebra K R] :
    (ι.point (R := R)).range ≤ (μ.point (R := R)).range := by
  have hk : RingHom.ker μ.pull.toRingHom ≤ RingHom.ker ι.pull.toRingHom := by
    rw [ι.ker_eq_vanish (L.separating_of_smooth redL.smooth),
      μ.ker_eq_vanish (M.separating_of_smooth redM.smooth)]
    exact fun _ hx x ht => hx x (h ht)
  exact fun x hx => (hμ.points x).mpr (hk.trans ((hι.points x).mp hx))

theorem scheme_iff (red : G.Reductive) (d : F.Data) (redL : L.Reductive)
    (redM : M.Reductive) (hι : ι.ClosedImmersion) (hμ : μ.ClosedImmersion)
    (hi : Matches ι e) (hj : Matches μ f) (a : J.Data) (b : P.Data) :
    roots a e ⊆ roots b f ↔ ∀ (R : Type) [CommRing R] [Algebra K R],
      (ι.point (R := R)).range ≤ (μ.point (R := R)).range := by
  rw [roots_le_iff red d redL redM hι hμ hi hj a b]
  exact ⟨scheme_le redL redM hι hμ,fun h => h K⟩


end
end PhaseTwo.DLevi
