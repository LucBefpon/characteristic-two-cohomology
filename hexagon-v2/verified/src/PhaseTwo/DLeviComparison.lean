import PhaseTwo.DLeviParameters

/-! # Containment of connected reductive subgroups from inclusion of signed roots -/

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


theorem range_le (red : G.Reductive) (redL : L.Reductive) (redM : M.Reductive)
    (hi : Matches ι e) (hj : Matches μ f) (hc : μ.ClosedImmersion)
    (h : ∀ α ∈ a.signedRoots, e α ∈ d.signedRoots ∧ f.symm (e α) ∈ b.signedRoots) :
    (ι.point (R := K)).range ≤ (μ.point (R := K)).range := by
  let := redL.domain
  let H := (μ.point (R := K)).range.comap (ι.point (R := K))
  have ht : J.T.τ.range ≤ H := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨z,hz⟩ := Matches.onto f (CharTwo.Lattice.pullPoints K e.symm.toLinearMap t)
    exact ⟨P.T.τ z,by rw [hj,hi,hz]⟩
  have hu {α : J.P} (hα : α ∈ a.signedRoots) (u : J.Parameter α) (t : K) : u.u t ∈ H :=
    parameter_range red redM hc hj (h _ hα).1 (h _ hα).2 (push_parameter hi u rfl) t
  obtain ⟨r,n⟩ := root_structure K L redL J a
  let p := r.rootGroups n
  have htop : H = ⊤ := by
    refine simple_generate redL a p H ht (fun α ha _ t => ?_)
    exact ⟨hu ((a.mem_signedRoots _).mpr (.inl ha)) _ t,
      hu ((a.mem_signedRoots _).mpr (.inr (by rwa [neg_neg]))) _ t⟩
  rintro _ ⟨x,rfl⟩
  change x ∈ H
  rw [htop]
  exact Subgroup.mem_top _


end
end PhaseTwo.DLevi
