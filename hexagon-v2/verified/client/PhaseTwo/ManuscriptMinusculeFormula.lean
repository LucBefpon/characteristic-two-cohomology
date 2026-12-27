import PhaseTwo.ManuscriptMinusculeValue

/-!
# The printed sum for an arbitrary minuscule weight, including nonsimply laced systems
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

open MvPolynomial

def partitions (d : F.Data) (lam : F.P) :=
  selections d Finset.univ (lam - d.w₀ lam) (d.degree lam).toNat

def polynomial (d : F.Data) (lam : F.P) : MvPolynomial ↥d.roots K :=
  ∑ s ∈ partitions d lam, ∏ j ∈ s, X j

def c (hp : Pinned p) (i : ↥d.roots) : G.Q :=
  G.model.linear (VminusCoord hp.red F d hp.spaces i)

def sum (hp : Pinned p) (lam : F.P) : G.Q :=
  ∑ s ∈ partitions d lam, ∏ j ∈ s, c hp j

theorem in_coordinates (hp : Pinned p) (lam : F.P) :
    sum hp lam = (Q_B_equiv hp.red F d hp.spaces (polynomial d lam)).val := by
  change sum hp lam = (Q_B F).val (Q_B_equiv hp.red F d hp.spaces (polynomial d lam))
  unfold sum polynomial
  simp only [map_sum,map_prod,Subalgebra.val_apply,Q_B_equiv_X,c]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem eval_polynomial (d : F.Data) (lam : F.P) (u : ↥d.roots → K) :
    aeval u (polynomial d lam) = terms u Finset.univ lam (d.w₀ lam) (d.degree lam).toNat := by
  simp only [polynomial,terms,partitions,map_sum,map_prod,aeval_X]

theorem formula (hp : Pinned p) (hm : IsMinuscule d lam) :
    initialForm hp.red F d (cascade p) (dominant hm) = sum hp lam := by
  let z : Q_B F := ⟨_,initialForm_mem_Q_B hp.red F d (cascade p) (dominant hm)⟩
  let e := Q_B_equiv hp.red F d hp.spaces
  have he : e.symm z = polynomial d lam := by
    apply sub_eq_zero.mp
    apply mvPolynomial_eq_zero_of_aeval
    intro u
    let v := Fintype.linearCombination K (fun i : ↥d.roots =>
      (p.root i.val i.property).minus.vector) u
    have hv : mkVminus F v = VminusEquiv hp.red F d hp.spaces u := rfl
    have hv' := Q_B_equiv_eval hp.red F d hp.spaces (e.symm z) v
    change G.model.atVector v (e (e.symm z)).val = _ at hv'
    rw [e.apply_symm_apply,hv,LinearEquiv.symm_apply_apply] at hv'
    rw [map_sub,eval_polynomial,← hv',sub_eq_zero]
    unfold v
    rw [Fintype.linearCombination_apply]
    exact value u hp hm
  rw [in_coordinates,← he]
  exact congrArg Subtype.val (e.apply_symm_apply z).symm

end
end PhaseTwo.ManuscriptMinuscule
