import PhaseTwo.ManuscriptMinusculeBase

/-!
# The equivalence between the actual weight orbit and the E₈ root labels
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
    {a b μ lam ν : F.P} {x y f : A}

open CharTwo.DegreeTable
variable {ht : HasType d typeE7} (hp : Pinned p) (sc : SimplyConnected ht)

abbrev Label := ↥(typeE8.posRoots.filter (fun δ => δ 7 = 1))

include hp sc

theorem orbit_index :
    ∃ e : ↥(weylOrbit d (sc.omega 6)) ≃ Fin 56,
      ∀ μ, sc.weightEquiv μ.val = ofList 7 (e7Orbit56L.getD (e μ).val []) := by
  have ex (μ : ↥(weylOrbit d (sc.omega 6))) :
      ∃ i : Fin 56, sc.weightEquiv μ.val = ofList 7 (e7Orbit56L.getD i.val []) := by
    have h := (congrArg (fun S : Finset F.P => μ.val ∈ S) (e7_weylOrbit_eq hp.red sc).1).mp μ.property
    rw [List.mem_toFinset,List.mem_map] at h
    obtain ⟨v,hv,he⟩ := h
    obtain ⟨k,hk,hget⟩ := List.mem_iff_getElem.mp hv
    have hl : e7Orbit56L.length = 56 := by decide
    refine ⟨⟨k,hl ▸ hk⟩,?_⟩
    rw [← he,LinearEquiv.apply_symm_apply]
    simp [List.getD_eq_getElem?_getD,hk,hget]
  choose e he using ex
  have hi : Function.Injective e := fun i j h => Subtype.ext
    (sc.weightEquiv.injective (by rw [he i,he j,h]))
  exact ⟨Equiv.ofBijective e (by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hi,by rw [Fintype.card_coe,Fintype.card_fin,(e7_weylOrbit_eq hp.red sc).2]⟩),he⟩

theorem root_index :
    ∃ e : ↥(weylOrbit d (sc.omega 6)) ≃ Label,
      ∀ μ, -ht.rootMap (alTarget (e μ).val) = (2 : ℤ) • μ.val := by
  obtain ⟨j,hj⟩ := orbit_index hp sc
  obtain ⟨r,hr⟩ := e8_atamanova_luzgarev_matching.2.2
  refine ⟨j.trans r.symm,fun μ => ?_⟩
  have he := (hr (r.symm (j μ))).2.1
  rw [Equiv.apply_symm_apply] at he
  rw [Equiv.trans_apply,he,map_neg,neg_neg]
  apply sc.weightEquiv.injective
  rw [map_smul,hj]
  ext i
  rw [sc.weightEquiv_apply,ht.pair_rootMap_simpleCoroot]
  exact (e7_56_weyl_translates K (j μ)).1 i

end
end PhaseTwo.ManuscriptMinuscule
