import PhaseTwo.ManuscriptMinusculeTop

/-!
# The degree bounds every positive decomposition of λ − w₀λ
-/
namespace PhaseTwo.ManuscriptMinuscule
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Highest CharTwo.Spin
open _root_.PhaseTwo.Manuscript.Parabolic
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c μ lam ν : F.P} {x y f : A}

theorem target (hp : Pinned p) (hm : IsMinuscule d lam) :
    d.w₀ lam ∈ weylOrbit d lam := by
  let f := principalMinor hp.red F d lam (dominant hm)
  have h : Chain p lam f lam f := .start
  exact (h.long hp hm (principalMinor_spec hp.red F d lam (dominant hm))).weyl

theorem minimum (hp : Pinned p) (hm : IsMinuscule d lam) :
    Minimum d lam (d.w₀ lam) (d.degree lam).toNat := by
  intro l hl
  let P := fun n : ℕ => ∃ t : List ↥d.roots, total t = lam - d.w₀ lam ∧ t.length = n
  have e : ∃ n, P n := ⟨_,l,hl,rfl⟩
  obtain ⟨t,ht,hk⟩ := Nat.find_spec e
  have hmin : Minimum d lam (d.w₀ lam) t.length :=
    fun s hs => hk.le.trans (Nat.find_min' e ⟨s,hs,rfl⟩)
  have htop := top_coeff hp hm (mem_weylOrbit_self d lam) (target hp hm) hmin ht
  have hc := (initial hp hm (fun _ => 1) t).1
  apply le_trans _ (hmin l hl)
  by_contra! hn
  exact one_ne_zero (htop.symm.trans (Polynomial.X_pow_dvd_iff.mp hc _ hn))

end
end PhaseTwo.ManuscriptMinuscule
