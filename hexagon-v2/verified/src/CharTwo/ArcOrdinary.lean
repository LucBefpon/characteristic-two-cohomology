import CharTwo.ArcDegreeComparison
import CharTwo.CascadePath
import CharTwo.SymbolFlagComparison

/-! # Reduction to ordinary representations and a single polynomial path -/
namespace CharTwo
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

theorem Lattice.character_separates_points {K : Type} [Field K] {r : ℕ} {s t : TorusPoints K r}
    (h : ∀ a, character a s = character a t) : s = t := by
  funext i
  have f (u : TorusPoints K r) : character (fun j => if i = j then 1 else 0) u = u i := by
    unfold character
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [← f s,← f t,h]

namespace AffineGroup.Flag.Data
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {c : G.Arc K} {s : G.Smooth}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem Representative.norm (w : d.Representative) {J : Subgroup (G.Point K)} (h : d.FixesNorm J)
    {t : G.Point K} (ht : t ∈ F.T.τ.range) : t * (w.n*t⁻¹*w.n)⁻¹ ∈ J := by
  obtain ⟨u,rfl⟩ := ht
  obtain ⟨v,hv,he⟩ := w.acts u
  obtain ⟨v',he',hm⟩ := h u
  have eq : v = v' := character_separates_points fun a => (he a).symm.trans (he' a)
  subst v'
  rw [map_mul,← hv,w.inv] at hm
  rwa [mul_inv_rev,mul_inv_rev,inv_inv,w.inv,← mul_assoc w.n]

namespace OrdinaryData
variable (p : d.OrdinaryData)

theorem test_of_norm (di : c.Dilates d)
    (fix : d.FixesNorm ((G.involutionAction s).stabilizer c.involution))
    (ht : c.tangent ≠ 0) (cell : p.cell.Open (c.specialize 1))
    (hd : Arc.DenseBorel d.boundedWeights c.tangent) :
    p.cell.TestOrbit c := by
  refine ⟨ht,cell,hd,?_⟩
  intro t h
  have hm := p.representative.norm fix h
  have hj := F.T.τ.range.mul_mem h (F.T.τ.range.inv_mem (p.representative.torus h))
  exact ⟨hj,c.fixed_tangent di.sweeps hj ((c.mem_stabilizer_involution s _).mp hm)⟩

theorem results [IsDomain A] [IsReduced ↥(Vertex.Puncture G.polyD)]
    (di : c.Dilates d) (fix : d.FixesNorm ((G.involutionAction s).stabilizer c.involution))
    (ht : c.tangent ≠ 0) (cell : p.cell.Open (c.specialize 1))
    (hd : Arc.DenseBorel d.boundedWeights c.tangent)
    (high : Vertex.SectionHigh G.polyD) : c.Results s d :=
  Arc.results s p.ordinary (p.test_of_norm di fix ht cell hd)
    di.sweeps fix p.parameters p.positive high

end OrdinaryData
end AffineGroup.Flag.Data
end
end CharTwo
