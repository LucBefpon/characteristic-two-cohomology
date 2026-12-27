import PhaseTwo.ManuscriptBoundRootConjugacy

/-! # Corollary 10.3, extreme lines for the flag orbit -/
namespace PhaseTwo.ManuscriptBound
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol PhaseTwo.Manuscript.Forms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r : ℕ} {T : G.Torus r} {H : Subgroup (G.Point K)}

open Point Polynomial
variable [IsAlgClosed K] [Algebra.FiniteType K A]
  {V : Type} [AddCommGroup V] [Module K V] {π : Action K (G.Point K) V} {D : Set V}

/- Apply the geometric orbit construction of SymbolOrbitRealized using
the preceding torus comparison, in any characteristic. -/
theorem extreme (H : LineOrbit π D) (d : F.Data)
    (hc : F.T.SelfCentralizing) :
    ∃ i x, d.ExtremeOrbit π i x := by
  let := H.finite
  obtain ⟨x,hx,hn,hb⟩ := H.fixed F.positive.1
  have ht : F.T.τ.range ≤ Projective.line π x := F.torus_plus.trans hb
  have hs := F.T.split_regular H.regular
  obtain ⟨i,hi⟩ := F.T.line_eigen hs hn ht
  refine ⟨i,x,hs,H.regular,hn,F.T.test_eig_iff.mpr hi,?_,?_⟩
  · intro P hP hf t
    have hle : Set.range (fun z => specializeAt z P) ⊆ (Projective.line π x : Set (G.Point K)) := by
      rintro _ ⟨z,rfl⟩
      exact ⟨1,by rw [hf,one_smul]⟩
    exact F.positive.contains_connected (H.regular.line_closed hn) (H.solvable _ hx hn) hb
      P.connected_path ⟨0,hP⟩ hle ⟨t,rfl⟩
  intro j y hy hm hl
  have hY := H.cone.limit hx hl
  have hT : F.T.τ.range ≤ Projective.line π y := fun t ht => ⟨_,hy _ ht⟩
  obtain ⟨n,hN,c,he⟩ := (adjust hc).line H.regular ht hT hn hm
    (H.transitive _ hx hn _ hY hm)
  obtain ⟨w,hw,hw'⟩ := F.normalizer_action (Subgroup.mem_normalizer_iff''.mp hN)
  exact ⟨n,w,c,hw,hw',he⟩

theorem extremeOrbit [IsDomain A] (d : F.Data) (hc : F.T.SelfCentralizing) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V)
      (π : Action K (G.Point K) V) (i : F.P) (x : V), d.ExtremeOrbit π i x := by
  obtain ⟨V,_,_,π,D,H⟩ := G.lineOrbit_exists
  obtain ⟨i,x,h⟩ := extreme H d hc
  exact ⟨V,inferInstance,inferInstance,π,i,x,h⟩

end
end PhaseTwo.ManuscriptBound
