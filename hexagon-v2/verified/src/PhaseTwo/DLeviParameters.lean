import LeviCheck.Position

/-! # Every parameter of a matched signed root lies in the subgroup -/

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


omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem push_tangent (hm : Matches ι e) {α : J.P} {β : F.P}
    (u : J.Parameter α) (he : e α = β) :
    (push_parameter hm u he).vector = ι.tangent u.vector := by
  let q := push_parameter hm u he
  apply Subtype.ext
  apply Dual.ext
  intro x
  rw [Parameter.vector_apply,Hom.tangent_apply,Parameter.vector_apply]
  have hp : q.path.eval x = u.path.eval (ι.pull x) := by
    apply Polynomial.funext
    intro t
    change (Point.specializeAt t q.path).eval x = (Point.specializeAt t u.path).eval (ι.pull x)
    rw [q.path_at,u.path_at]
    exact Hom.point_eval ι _ x
  rw [hp]

theorem signed_line (red : G.Reductive) {β : F.P} (hβ : β ∈ d.signedRoots) :
    ∃ u : F.Parameter β, u.vector ≠ 0 := by
  let := red.domain
  obtain ⟨r,n⟩ := root_structure K G red F d
  let p := r.rootGroups n
  have hs : p.RootSpaces := r.spaces n
  rcases (d.mem_signedRoots β).mp hβ with h|h
  · exact ⟨(p.root β h).plus,hs.plus_nonzero h⟩
  have he : ∃ u : F.Parameter (- -β), u.vector ≠ 0 :=
    ⟨(p.root (-β) h).minus,hs.minus_nonzero h⟩
  rwa [neg_neg] at he

theorem parameter_range (red : G.Reductive) (redL : L.Reductive)
    (hi : ι.ClosedImmersion) (hm : Matches ι e) {β : F.P}
    (hβ : β ∈ d.signedRoots) (hα : e.symm β ∈ a.signedRoots)
    (q : F.Parameter β) (t : K) : q.u t ∈ (ι.point (R := K)).range := by
  obtain ⟨r,n⟩ := root_structure K G red F d
  obtain ⟨u,hu⟩ := signed_line redL hα
  have hn : (push_parameter hm u (e.apply_symm_apply β)).vector ≠ 0 := by
    rw [push_tangent]
    exact fun h => hu (ι.inj_tangent hi (h.trans (map_zero _).symm))
  obtain ⟨c,hc⟩ := Parameter.unique_up_to_scale r.support n r hβ q _ hn
  exact ⟨u.u (c*t),(hc t).symm⟩


end
end PhaseTwo.DLevi
