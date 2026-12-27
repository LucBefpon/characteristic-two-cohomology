import CharTwo.VertexTorusPower
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.DFinsupp

/-! # Generalized eigenspaces for the ordinary regular action

Work with the finite-dimensional stable pieces of the coordinate ring.
A product of generalized eigenvectors has the product eigenvalue.
-/

noncomputable section
namespace PhaseTwo.Manuscript.Forms.Realization

open Module Module.End CharTwo CharTwo.Symbol CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 550000
variable {L V B : Type} [Field L] [AddCommGroup V] [Module L V]
  [CommRing B] [Algebra L B]

/-- A shift in the maximal generalized eigenspace can be undone. -/
theorem primaryShift (f : End L V) (a : L) {x : V}
    (h : f x - a • x ∈ f.maxGenEigenspace a) : x ∈ f.maxGenEigenspace a := by
  obtain ⟨n,hn⟩ := (mem_maxGenEigenspace _ _ _).mp h
  refine (mem_maxGenEigenspace _ _ _).mpr ⟨n+1,?_⟩
  rw [pow_succ,mul_apply_eq_comp]
  exact hn

theorem primaryProduct (g : B →ₐ[L] B) {x y : B} {a b : L}
    (hx : x ∈ maxGenEigenspace g.toLinearMap a) (hy : y ∈ maxGenEigenspace g.toLinearMap b) :
    x*y ∈ maxGenEigenspace g.toLinearMap (a*b) := by
  let f : End L B := g.toLinearMap
  obtain ⟨m,hm⟩ := (mem_maxGenEigenspace _ _ _).mp hx
  obtain ⟨n,hn⟩ := (mem_maxGenEigenspace _ _ _).mp hy
  clear hx hy
  induction m generalizing x y n with
  | zero =>
    rw [pow_zero,one_apply_eq_self] at hm
    rw [hm,zero_mul]
    exact Submodule.zero_mem _
  | succ m ih =>
    induction n generalizing y with
    | zero =>
      rw [pow_zero,one_apply_eq_self] at hn
      rw [hn,mul_zero]
      exact Submodule.zero_mem _
    | succ n jh =>
      have hm' : ((f-a • 1)^m) (g x-a • x) = 0 := by
        rw [pow_succ,mul_apply_eq_comp] at hm
        exact hm
      have hn' : ((f-b • 1)^n) (g y-b • y) = 0 := by
        rw [pow_succ,mul_apply_eq_comp] at hn
        exact hn
      have hgy : ((f-b • 1)^(n+1)) (g y) = 0 := by
        have hc : Commute (f-b • 1) f := (Commute.refl f).sub_left
          ((Commute.one_left f).smul_left b)
        change (((f-b • 1)^(n+1))*f) y = 0
        rw [(hc.pow_left _).eq,mul_apply_eq_comp,show ((f-b • 1)^(n+1)) y = 0 from hn,map_zero]
      apply primaryShift
      change g (x*y) - (a*b) • (x*y) ∈ _
      have he : g (x*y) - (a*b) • (x*y) =
          (g x-a • x)*g y + a • (x*(g y-b • y)) := by
        rw [map_mul,sub_mul,smul_mul_assoc,mul_sub,mul_smul_comm,smul_sub,smul_smul]
        abel
      rw [he]
      exact Submodule.add_mem _ (ih hm' _ hgy) (Submodule.smul_mem _ _ (jh hn'))

variable [IsAlgClosed L]

/-- The available eigenspace library gives the rank and disjointness
identities. Split off one primary piece and recurse on the stable image. -/
theorem primarySpan [Module.Finite L V] (f : End L V) :
    ⨆ a, f.maxGenEigenspace a = ⊤ := by
  suffices ∀ n, finrank L V ≤ n → ⨆ a, f.maxGenEigenspace a = ⊤ from this _ le_rfl
  intro n
  induction n generalizing V with
  | zero =>
    intro hn
    rw [← top_le_iff]
    simp only [Submodule.finrank_eq_zero.mp (show finrank L (⊤ : Submodule L V) = 0 by
      rw [finrank_top];exact Nat.eq_zero_of_le_zero hn),bot_le]
  | succ n ih =>
    intro hn
    cases subsingleton_or_nontrivial V with
    | inl h => exact top_unique fun v _ => (Subsingleton.elim (0 : V) v) ▸ Submodule.zero_mem _
    | inr h =>
      obtain ⟨v,a,hv,he⟩ := eigenvector f
      let U := f.genEigenrange a (finrank L V)
      let W := f.genEigenspace a (finrank L V)
      have hv' : v ∈ W := by
        dsimp only [W]
        rw [← maxGenEigenspace_eq_genEigenspace_finrank]
        exact eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.mpr he)
      have pos : 0 < finrank L W := finrank_pos_iff.mpr ⟨⟨⟨v,hv'⟩,0,fun e => hv (congrArg Subtype.val e)⟩⟩
      have rk : finrank L U + finrank L W = finrank L V := by
        let d (S : Submodule L V) := finrank L S
        exact (congrArg₂ Nat.add (congrArg d (genEigenrange_nat (f := f) (μ := a) (k := finrank L V)))
          (congrArg d (genEigenspace_nat (f := f) (μ := a) (k := finrank L V)))).trans
            (LinearMap.finrank_range_add_finrank_ker ((f - a • 1)^(finrank L V)))
      have hs (x : V) (hx : x ∈ U) : f x ∈ U :=
        map_genEigenrange_le (Submodule.mem_map_of_mem hx)
      have hu : U ≤ ⨆ a, f.maxGenEigenspace a := by
        have hi := ih (V := U) (f.restrict hs) (by omega)
        have hU : (⨆ a, (maxGenEigenspace (f.restrict hs : End L U) a).map U.subtype) = U := by
          rw [← Submodule.map_iSup,hi,Submodule.map_subtype_top]
        rw [← hU]
        apply iSup_mono
        intro b
        rw [maxGenEigenspace,genEigenspace_restrict]
        exact Submodule.map_comap_le _ _
      have hw : W ≤ ⨆ a, f.maxGenEigenspace a := by
        dsimp only [W]
        rw [← maxGenEigenspace_eq_genEigenspace_finrank]
        exact le_iSup _ a
      exact top_unique ((Submodule.eq_top_of_disjoint U W rk.ge
        (f.generalized_eigenvec_disjoint_range_ker a)) ▸ sup_le hu hw)

theorem orbitPrimary (G : AffineGroup L B) (g : G.Point L) :
    ⨆ a, (G.regularR g).maxGenEigenspace a = ⊤ := by
  apply top_unique
  intro x _
  let S := Vertex.orbitSpan G (G.σ x)
  let := Vertex.orbit_finite G (G.σ x)
  let f := (orbitSpan_stable G (G.σ x)).restrict g
  let j := G.σ.toLinearMap.comp S.subtype
  have h : (G.regularR g).comp j = j.comp f :=
    LinearMap.ext fun y => (G.regular_inv _ y.val).symm
  let v : S := ⟨G.σ x,Vertex.orbit_mem _ _⟩
  have he : j v = x := G.involutive x
  rw [← he]
  have hv : v ∈ ⨆ a, f.maxGenEigenspace a := by rw [primarySpan];exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun u => j u ∈ ⨆ a, (G.regularR g).maxGenEigenspace a) hv ?_ (by rw [map_zero];exact Submodule.zero_mem _)
    (fun _ _ hx hy => by rw [map_add];exact Submodule.add_mem _ hx hy)
  intro a y hy
  exact le_iSup (G.regularR g).maxGenEigenspace a
    (mapsTo_genEigenspace_of_comp j h a ⊤ hy)

#print axioms primaryProduct
#print axioms orbitPrimary

end PhaseTwo.Manuscript.Forms.Realization
