import CharTwo.FlagCoroot
import CharTwo.VertexTorusStructure

/-!
# A strictly positive integral functional from the opposite Borel

Choose a line in the closed orbit, fixed by the opposite Borel.
A positive root path in the positive Borel must move that line.
The top coefficient is a normalizer translate and has the same norm,
so the initial weight pairs negatively with the root. This supplies
a single functional working for all positive roots at once.
-/
namespace CharTwo.AffineGroup
open Point CharTwo.Lattice Symbol Polynomial CharTwo.Projective
noncomputable section
set_option autoImplicit false
variable {K A V : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [AddCommGroup V] [Module K V] {G : AffineGroup K A}
    {F : G.Flag} {π : Action K (G.Point K) V} {D : Set V}
    {n : ℕ} {b : Module.Basis (Fin n) K V} {a : F.P} {v : G.lie}

variable [CharP K 2]

theorem LineOrbit.negative (H : LineOrbit π D) (s : G.Smooth)
    {i : F.P} {x : V} (hx : x ∈ D) (hn : x ≠ 0)
    (he : x ∈ F.T.testWeights.eig π i) (ha : a ≠ 0) {P : G.Point K[X]}
    (hp : F.T.Scaled a P) (hm : ¬ ∀ t, π (specializeAt t P) x = x) :
    F.normalPair i a < 0 := by
  let := H.finite
  let q := F.T.split_regular H.regular
  obtain ⟨m,ht⟩ := Torus.Scaled.exists_top q H.regular hp ha he hn
  have hpos : 0 < m := by
    cases m with
    | zero => exact (hm (Torus.Scaled.Top.constant q H.regular hp ha he ht)).elim
    | succ m => exact Nat.succ_pos _
  let y := Torus.Scaled.component q i a P x m
  have hy : y ∈ D := H.cone.limit hx (Torus.Scaled.Top.limit q H.regular hp ha he ht)
  have hy' : y ∈ F.T.testWeights.eig π (ray i a m) := q.weight_proj _ _
  have h₁ : F.T.τ.range ≤ Projective.line π x := fun t h' => ⟨_,he _ h'⟩
  have h₂ : F.T.τ.range ≤ Projective.line π y := fun t h' => ⟨_,hy' _ h'⟩
  obtain ⟨g,hg,l,hl⟩ := (F.T.adjust s F.maximal).line H.regular h₁ h₂ hn ht.nonzero
    (H.transitive _ hx hn _ hy ht.nonzero)
  obtain ⟨w,hu,_⟩ := F.T.normalizer_action (Subgroup.mem_normalizer_iff''.mp hg)
  have hi : w i = ray i a m := hu.label he hy' ht.nonzero hl
  have hh := F.normalPair_invariant (g := g) (w := w) hu i i
  rw [hi] at hh
  exact (F.ray_sign ha hpos hh).1

theorem LineOrbit.strict_height (H : LineOrbit π D) (s : G.Smooth) (F : G.Flag) :
    ∃ l : F.P →+ ℤ, ∀ a, F.PositiveRoot a → 0 < l a := by
  let := H.finite
  obtain ⟨x,hx,hn,hb⟩ := H.fixed F.negative.1
  obtain ⟨i,hi⟩ := F.T.line_eigen (F.T.split_regular H.regular) hn (F.torus_minus.trans hb)
  let l : F.P →+ ℤ := {
    toFun a := -F.normalPair a i
    map_zero' := by simp [Flag.normalPair]
    map_add' := fun a b => by rw [F.normalPair_add,neg_add] }
  refine ⟨l,?_⟩
  rintro a ⟨ha,v,hv,hnv,hw⟩
  obtain ⟨f,hf⟩ := F.T.formalPath F.torus_plus F.positive.1.2.1 hv (a := a) hw
  let p : F.T.WeightPath a v :=
    ⟨f.path ha,f.scaled ha,fun b => by rw [f.coeff,hf]⟩
  change 0 < -F.normalPair a i
  rw [neg_pos,F.normalPair_symm]
  apply H.negative s hx hn (F.T.test_eig_iff.mpr hi) ha p.scaled
  intro he
  have hle : Set.range (fun z => specializeAt z p.path) ⊆ (Projective.line π x : Set (G.Point K)) := by
    rintro _ ⟨z,rfl⟩
    exact ⟨1,by rw [he,one_smul]⟩
  have hm := F.negative.contains_connected (H.regular.line_closed hn) (H.solvable _ hx hn) hb
    p.path.connected_path ⟨0,p.scaled.center⟩ hle
  have htor : v ∈ subgroupLie F.T.τ.range := p.inside fun t => by
    rw [← F.opposite]
    exact ⟨f.mem ha F.positive.1.1 t,hm ⟨t,rfl⟩⟩
  exact ha (Torus.Weight.unique (T := F.T) (a := a) hw (F.T.tangent_weight_zero htor) hnv)

end
end CharTwo.AffineGroup
