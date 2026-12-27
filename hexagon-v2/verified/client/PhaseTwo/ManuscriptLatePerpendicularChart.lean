import PhaseTwo.ManuscriptLatePerpendicularDiagram
import PhaseTwo.ManuscriptLateChartTransfer

/-! # Theorem 12.6, reduction along a single highest-root reflection -/
namespace PhaseTwo.ManuscriptLate.Perpendicular
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.PhaseTwo.AC CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open PhaseTwo.Residual PhaseTwo.Rep PhaseTwo.DerivedCover
set_option autoImplicit false
set_option maxHeartbeats 1020000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {M : AffineGroup K B} {ι : M.Hom G}
    {F : G.Flag} {D : M.Flag} {d : F.Data} {e : D.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} {hs : Function.Surjective π}
    {u : F.P →ₗ[ℤ] D.P} {hu : Function.Surjective u}
    [IsAlgClosed K]
open CharTwo.DegreeTable
variable {r k : ℕ} {R : CartanSystem r} {S : CartanSystem k}
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit

/-- A hypothetical simply connected counterexample for the group equation. -/
def ReducedType (K : Type) [Field K] (R : CartanSystem r) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (_ : Algebra.FiniteType K A)
    (G : AffineGroup K A) (F : G.Flag) (d : F.Data),
    Semisimple G ∧ DerivedCover.SimplyConnected G ∧ Nonempty (HasType d R) ∧
      IsReduced (A ⧸ Inversion.equations G.σ)

variable [CharP K 2] [Algebra.FiniteType K A]

theorem reflection (red : G.Reductive) (ht : HasType d R) (q : Slice R S) :
    ∃ (w : F.P ≃ₗ[ℤ] F.P) (n : G.Point K), F.Implements n w.toLinearMap ∧ n^2 = 1 ∧
      (∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots) ∧
      ∀ i : Node d, w i.val = i.val ↔ i ≠ ht.simpleEquiv q.j := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  obtain ⟨ha,hco⟩ := ht.rootMap_mem_and_coroot red q.pos
  let a := ht.rootMap q.a
  let v := (rank.rootGroups hd).root a ha
  have hp (i : Fin r) : Lattice.pair (ht.simple i) (d.coroot a) =
      if i = q.j then 1 else 0 := by
    unfold a
    rw [hco,ht.pair_simple_corootMap,q.pair]
  refine ⟨reflEquiv d a ha,v.n,v.implements,?_,sign rank.support ha ?_,?_⟩
  · rw [sq]
    exact inv_eq_iff_mul_eq_one.mp v.inv
  · intro i
    obtain ⟨j,rfl⟩ := ht.simpleEquiv.surjective i
    change 0 ≤ Lattice.pair (ht.simple j) _
    rw [hp]
    split <;> decide
  intro i
  obtain ⟨j,rfl⟩ := ht.simpleEquiv.surjective i
  change reflEquiv d a ha (ht.simple j) = ht.simple j ↔ _
  rw [refl_apply,hp,sub_eq_self,smul_eq_zero,or_iff_left ((d.positive _).mp ha).1,
    Ne,ht.simpleEquiv.injective.eq_iff]
  by_cases he : j = q.j <;> simp [he]

theorem descend (q : Slice R S) (h : ReducedType K R) : ReducedType K S := by
  obtain ⟨A,_,_,_,G,F,d,hG,hc,⟨ht⟩,hr⟩ := h
  have red := hG.reductive
  obtain ⟨w,n,hn,hi,hsign,hfix⟩ := reflection red ht q
  obtain ⟨s,π,hs,ha⟩ := anti_exists hn ((Chart.invol_iff n).mp hi)
  obtain ⟨θ,hθ,hf,hred⟩ := normalizer_reduced red d ha hn hi hr
  have redM := hf.source (central_reductive red d hs)
  have hz := fixed_embedding (F := F) (hs := hs) hθ
  obtain ⟨D,e,u,hu,p,b⟩ := hz.base red redM d hn hi ha
  have hp := (root_structure K G red F d).1.support.positive
  obtain ⟨hm,hcm⟩ := simply redM (coordinates ha p hz b hp hsign hfix
    (ManuscriptNormal.coordinates hG hc d))
  exact ⟨Hull.Coord (fixed θ),inferInstance,inferInstance,inferInstance,Hull.scheme (fixed θ),D,e,
    hm,hcm,diagram ha p hz b hp hsign ht q hfix,hred hm hcm⟩

end
end PhaseTwo.ManuscriptLate.Perpendicular
