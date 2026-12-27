import CharTwo.SymbolTorusLines
import CharTwo.SymbolOrbitRank
import CharTwo.SmoothDomain

/-!
# Root rank and reduced root support from self-centralization

Pass to the closed orbit of complete flags of a faithful representation.
A positive Borel fixes a line. Curves in its stabilizer through the
identity stay in that Borel. Torus-fixed limits in the orbit are
normalizer translates, so all hypotheses of the extremal weight
argument hold for this orbit.
-/
namespace CharTwo.AffineGroup
open Point CharTwo.Lattice Symbol Polynomial
noncomputable section
set_option autoImplicit false
variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [AddCommGroup V] [Module K V] {π : Action K (G.Point K) V} {D : Set V} {F : G.Flag}

theorem Point.connected_path [Infinite K] (P : G.Point K[X]) :
    G.Connected (Set.range (fun t => specializeAt t P)) := by
  apply Hull.connected_test _ (Set.range_nonempty _)
  intro a b hz
  have he : P.eval a * P.eval b = 0 := Polynomial.funext fun t => by
    rw [eval_mul,← specializeAt_eval,← specializeAt_eval,eval_zero]
    exact hz _ ⟨t,rfl⟩
  rcases mul_eq_zero.mp he with ha|hb
  · left
    rintro _ ⟨t,rfl⟩
    rw [specializeAt_eval,ha,eval_zero]
  right
  rintro _ ⟨t,rfl⟩
  rw [specializeAt_eval,hb,eval_zero]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem LineOrbit.extreme (H : LineOrbit π D) (d : F.Data)
    (s : G.Smooth) (hc : F.T.SelfCentralizing) :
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
  obtain ⟨n,hN,c,he⟩ := (hc.adjust s).line H.regular ht hT hn hm
    (H.transitive _ hx hn _ hY hm)
  obtain ⟨w,hw,hw'⟩ := F.normalizer_action (Subgroup.mem_normalizer_iff''.mp hN)
  exact ⟨n,w,c,hw,hw',he⟩

namespace Flag.Data
variable (d : F.Data)

theorem extremeOrbit (red : G.Reductive) (hc : F.T.SelfCentralizing) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V)
      (π : Action K (G.Point K) V) (i : F.P) (x : V), d.ExtremeOrbit π i x := by
  let := red.domain
  obtain ⟨V,_,_,π,D,H⟩ := G.lineOrbit_exists
  obtain ⟨i,x,h⟩ := H.extreme d red.smooth hc
  exact ⟨V,inferInstance,inferInstance,π,i,x,h⟩

theorem root_criterion (red : G.Reductive) (hc : F.T.SelfCentralizing) :
    d.RootRank ∧ d.NoDouble := by
  obtain ⟨_,_,_,_,_,_,H⟩ := d.extremeOrbit red hc
  exact H.root_criterion red hc

end Flag.Data
end
end CharTwo.AffineGroup
