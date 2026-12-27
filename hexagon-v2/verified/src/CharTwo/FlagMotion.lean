import CharTwo.FlagReplace
import CharTwo.SymbolOrbitRealized

/-!
# Moving a flag by a prescribed tangent weight

A weight path with nonzero tangent of nonzero weight cannot lie in both
opposite Borels. The Borel that misses the path fixes a line in the
closed orbit of flags. The path moves this line. After passing to the
limit on that orbit we get a normalizer element with nonzero displacement.
-/
namespace CharTwo.AffineGroup
open Point CharTwo.Lattice Symbol Polynomial CharTwo.Projective
noncomputable section
set_option autoImplicit false
variable {K A V : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [AddCommGroup V] [Module K V] {G : AffineGroup K A}
    {F : G.Flag} {π : Action K (G.Point K) V} {D : Set V}
    {n : ℕ} {b : Module.Basis (Fin n) K V} {a : F.P} {v : G.lie}

theorem Torus.MatrixModel.flag_orbit [IsDomain A] [Module.Finite K V] (M : Torus.MatrixModel π b) :
    ∃ D : Set (FlagForm K V n), (∀ x ∈ D, x.Coherent) ∧ LineOrbit (Form.act (Slots n) π) D := by
  have hd : Module.finrank K V = n := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  let := Form.finite K V (Slots n)
  have hr := Form.regular M.reg (Slots n)
  have he : Projective.Cone (Form.act (Slots n) π) {x : FlagForm K V n | x.Coherent} := by
    rw [← hd]
    exact FlagForm.cone π
  obtain ⟨E,hE,hc,ht⟩ := he.closed_orbit hr
  refine ⟨E,fun _ hx => hE hx,inferInstance,hr,hc,ht,fun x hx hn => ?_⟩
  exact FlagForm.Coherent.solvable (hE hx) hn hd M.injective _ fun _ h => h

omit [Algebra.FiniteType K A] in
theorem Flag.missed (p : F.T.WeightPath a v) (ha : a ≠ 0) (hw : F.T.Weight a v) (hv : v ≠ 0) :
    ∃ B : Subgroup (G.Point K), G.Borel B ∧ F.T.τ.range ≤ B ∧
      ¬ ∀ t, specializeAt t p.path ∈ B := by
  by_cases hp : ∀ t, specializeAt t p.path ∈ F.plus
  · refine ⟨_,F.negative,F.torus_minus,fun hm => ?_⟩
    have ht : v ∈ subgroupLie F.T.τ.range := p.inside fun t => by
      rw [← F.opposite]
      exact ⟨hp t,hm t⟩
    exact ha (hw.unique (F.T.tangent_weight_zero ht) hv)
  exact ⟨_,F.positive,F.torus_plus,hp⟩

theorem LineOrbit.motion (H : LineOrbit π D)
    (p : F.T.WeightPath a v) (ha : a ≠ 0) (hw : F.T.Weight a v) (hv : v ≠ 0) :
    ∃ i x, x ∈ D ∧ x ≠ 0 ∧ x ∈ F.T.testWeights.eig π i ∧
      ¬ ∀ t, π (specializeAt t p.path) x = x := by
  obtain ⟨B,hb,ht,hp⟩ := F.missed p ha hw hv
  obtain ⟨x,hx,hn,hl⟩ := H.fixed hb.1
  let := H.finite
  obtain ⟨i,hi⟩ := F.T.line_eigen (F.T.split_regular H.regular) hn (ht.trans hl)
  refine ⟨i,x,hx,hn,F.T.test_eig_iff.mpr hi,fun he => hp fun t => ?_⟩
  have hle : Set.range (fun z => specializeAt z p.path) ⊆ (Projective.line π x : Set (G.Point K)) := by
    rintro _ ⟨z,rfl⟩
    exact ⟨1,by rw [he,one_smul]⟩
  exact hb.contains_connected (H.regular.line_closed hn) (H.solvable _ hx hn) hl
    p.path.connected_path ⟨0,p.scaled.center⟩ hle ⟨t,rfl⟩

variable [CharP K 2]

theorem Torus.MatrixModel.displaced [IsDomain A] [Module.Finite K V] (M : Torus.MatrixModel π b)
    (s : G.Smooth) (h : F.T.SelfCentralizing)
    (p : F.T.WeightPath a v) (ha : a ≠ 0) (hw : F.T.Weight a v) (hv : v ≠ 0) :
    ∃ (g : G.Point K) (w : F.P ≃ₗ[ℤ] F.P) (i : F.P) (m : ℕ),
      F.Implements g w.toLinearMap ∧ 0 < m ∧ w i = ray i a m ∧ ∀ j, j - w j ∈ (ℤ ∙ a) := by
  obtain ⟨E,hE,H⟩ := M.flag_orbit
  obtain ⟨i,x,hx,hn,he,hm⟩ := H.motion p ha hw hv
  let := H.finite
  let q := F.T.split_regular H.regular
  obtain ⟨m,ht⟩ := Torus.Scaled.exists_top q H.regular p.scaled ha he hn
  have hpos : 0 < m := by
    cases m with
    | zero => exact (hm (Torus.Scaled.Top.constant q H.regular p.scaled ha he ht)).elim
    | succ m => exact Nat.succ_pos _
  let y := Torus.Scaled.component q i a p.path x m
  have hy : y ∈ E := H.cone.limit hx (Torus.Scaled.Top.limit q H.regular p.scaled ha he ht)
  have hy' : y ∈ F.T.testWeights.eig (Form.act (Slots n) π) (ray i a m) := q.weight_proj _ _
  have h₁ : F.T.τ.range ≤ Projective.line (Form.act (Slots n) π) x := fun t h' => ⟨_,he _ h'⟩
  have h₂ : F.T.τ.range ≤ Projective.line (Form.act (Slots n) π) y := fun t h' => ⟨_,hy' _ h'⟩
  obtain ⟨g,hg,l,hl⟩ := (h.adjust s).line H.regular h₁ h₂ hn ht.nonzero
    (H.transitive _ hx hn _ hy ht.nonzero)
  obtain ⟨w,hu,_⟩ := F.T.normalizer_action (Subgroup.mem_normalizer_iff''.mp hg)
  exact ⟨g,w,i,m,hu,hpos,hu.label he hy' ht.nonzero hl,
    Torus.Scaled.displacement (F.T.split_regular M.reg) M.reg p.scaled ha q he M
      (hE x hx) hn hu hl ht.nonzero⟩

end
end CharTwo.AffineGroup
