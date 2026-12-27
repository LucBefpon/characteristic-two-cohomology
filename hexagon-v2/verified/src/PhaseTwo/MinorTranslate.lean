import PhaseTwo.MinorCell

/-!
# A generating family of translates with prescribed powers

A dominant minor whose simple multiplicities are zero or n has the
same class modulo n-th powers as each right translate over the function
field. Clearing the n-th powers is possible in the coordinate algebra.
The family of all translates has no common zero.
-/
namespace PhaseTwo.Minor
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {a b lam : F.P} {f : A}

variable [IsAlgClosed K] [Algebra.FiniteType K A] {n : ℕ}

theorem translate_span (hf : F.Minor lam f) :
    1 ∈ Ideal.span (Set.range (fun g : G.Point K => G.rightPull g f)) := by
  by_contra h
  obtain ⟨J,hJ,hsub⟩ := Ideal.exists_le_maximal _ (mt (Ideal.eq_top_iff_one _).mp h)
  obtain ⟨p,hp⟩ := Vertex.maximal_character K J
  let g : G.Point K := ⟨p⟩
  have h₀ := hsub (Ideal.subset_span ⟨g⁻¹,rfl⟩)
  rw [← hp] at h₀
  have h₁ : g.eval (G.rightPull g⁻¹ f) = (g * g⁻¹).eval f := G.regular_right f g⁻¹ g
  rw [mul_inv_cancel,Point.one_eval,Algebra.algebraMap_self_apply,hf.norm] at h₁
  exact one_ne_zero (h₁.symm.trans h₀)

variable [CharP K 2]

theorem translate_ratio (red : G.Reductive) (hn : 0 < n) (hd : d.Dominant lam)
    (hf : F.Minor lam f)
    (hm : ∀ i ∈ simpleRoots d.roots,
      Lattice.pair lam (d.coroot i) = 0 ∨ Lattice.pair lam (d.coroot i) = (n : ℤ))
    (g : G.Point K) : Ratio n f (G.rightPull g f) := by
  let := red.domain
  obtain ⟨rank,hnd⟩ := root_structure K G red F d
  let p := rank.rootGroups hnd
  suffices preserving G hf.nonzero hn = ⊤ by
    have h : g ∈ preserving G hf.nonzero hn := this.symm ▸ (Subgroup.mem_top _)
    exact h
  apply LeviCheck.Position.simple_generate red d p
  · rintro _ ⟨t,rfl⟩
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (character (-lam) t : K) hn
    change Ratio n f (G.rightPull (F.T.τ t) f)
    refine ⟨algebraMap K A r,1,one_ne_zero,?_⟩
    rw [one_pow,one_mul,← map_pow,hr,← Algebra.smul_def]
    exact hf.torus t
  intro a ha hs t
  refine ⟨root_ratio red hd hf (rank.spaces hnd) ha hs (hm a hs) t,?_⟩
  have h : G.rightPull ((p.root a ha).minus.u t) f = f :=
    hf.lower _ ((p.root a ha).negative t)
  change Ratio n f (G.rightPull ((p.root a ha).minus.u t) f)
  rw [h]
  exact Ratio.refl _ _

theorem translate_power (red : G.Reductive) (hn : 0 < n) (hd : d.Dominant lam)
    (hf : F.Minor lam f)
    (hm : ∀ i ∈ simpleRoots d.roots,
      Lattice.pair lam (d.coroot i) = 0 ∨ Lattice.pair lam (d.coroot i) = (n : ℤ))
    (g : G.Point K) : ∃ r, G.rightPull g f * f^(n-1) = r^n := by
  let := red.domain
  let := red.normal
  exact Ratio.clear hn (translate_ratio red hn hd hf hm g)

end
end PhaseTwo.Minor
