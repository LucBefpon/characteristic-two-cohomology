import PhaseTwo.ManuscriptBoundDataFormal
import CharTwo.FlagCoroot
import PhaseTwo.ManuscriptBoundRootConjugacy

/-! # Corollary 10.3, coroot and positive pairing from the opposite line -/
namespace PhaseTwo.ManuscriptBound
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r : ℕ} {T : G.Torus r} {H : Subgroup (G.Point K)}

namespace BorelLift
open Point Polynomial CharTwo.Projective

variable [IsAlgClosed K] [Algebra.FiniteType K A] {a i : F.P}
  {V : Type} [AddCommGroup V] [Module K V] {π : Action K (G.Point K) V} {D : Set V}
  {n : ℕ} {b : Module.Basis (Fin n) K V}

/-- The opposite Borel's fixed line must move along each positive tangent weight. -/
theorem moves (l : ℕ) [Fact l.Prime] [CharP K l] (H : LineOrbit π D)
    {x : V} (hx : x ∈ D) (hn : x ≠ 0) (hb : F.minus ≤ Projective.line π x)
    (h : F.PositiveRoot a) :
    ∃ (P : G.Point K[X]), F.T.Scaled a P ∧ ¬ ∀ t, π (specializeAt t P) x = x := by
  obtain ⟨ha,v,hv,hnv,hw⟩ := h
  obtain ⟨f,hf⟩ := formalPath l F.torus_plus F.positive.1.2.1 hv (a := a) hw
  let p : F.T.WeightPath a v :=
    ⟨f.path ha,f.scaled ha,fun b => by rw [f.coeff,hf]⟩
  refine ⟨p.path,p.scaled,?_⟩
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

/-- One top coefficient gives both the sign of the pairing and the
integral coroot, combining the arguments of FlagMotion and FlagChamber. -/
theorem positive_coroot [Module.Finite K V] (M : Torus.MatrixModel π b)
    (h : F.T.SelfCentralizing) {E : Set (FlagForm K V n)}
    (hE : ∀ x ∈ E, x.Coherent) (H : LineOrbit (Form.act (Slots n) π) E)
    {x : FlagForm K V n} (hx : x ∈ E) (hn : x ≠ 0)
    (he : x ∈ F.T.testWeights.eig (Form.act (Slots n) π) i)
    (ha : a ≠ 0) {P : G.Point K[X]} (hp : F.T.Scaled a P)
    (hm : ¬ ∀ t, Form.act (Slots n) π (specializeAt t P) x = x) :
    F.normalPair i a < 0 ∧ ∃ y, F.Coroot a y := by
  let := H.finite
  let q := F.T.split_regular H.regular
  obtain ⟨m,ht⟩ := Torus.Scaled.exists_top q H.regular hp ha he hn
  have hpos : 0 < m := by
    cases m with
    | zero => exact (hm (Torus.Scaled.Top.constant q H.regular hp ha he ht)).elim
    | succ m => exact Nat.succ_pos _
  let y := Torus.Scaled.component q i a P x m
  have hy : y ∈ E := H.cone.limit hx (Torus.Scaled.Top.limit q H.regular hp ha he ht)
  have hy' : y ∈ F.T.testWeights.eig (Form.act (Slots n) π) (ray i a m) := q.weight_proj _ _
  have h₁ : F.T.τ.range ≤ Projective.line (Form.act (Slots n) π) x := fun t h' => ⟨_,he _ h'⟩
  have h₂ : F.T.τ.range ≤ Projective.line (Form.act (Slots n) π) y := fun t h' => ⟨_,hy' _ h'⟩
  obtain ⟨g,hg,l,hl⟩ := (adjust h).line H.regular h₁ h₂ hn ht.nonzero
    (H.transitive _ hx hn _ hy ht.nonzero)
  obtain ⟨w,hu,_⟩ := F.T.normalizer_action (Subgroup.mem_normalizer_iff''.mp hg)
  have hi : w i = ray i a m := hu.label he hy' ht.nonzero hl
  have hh := F.normalPair_invariant (g := g) (w := w) hu i i
  rw [hi] at hh
  exact ⟨(F.ray_sign ha hpos hh).1,reflection_of_displacement ha hu hpos hi
    (Torus.Scaled.displacement (F.T.split_regular M.reg) M.reg hp ha q he M
      (hE x hx) hn hu hl ht.nonzero)⟩

end BorelLift

end
end PhaseTwo.ManuscriptBound
