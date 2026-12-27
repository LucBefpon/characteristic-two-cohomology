import PhaseTwo.CReviewAction
import PhaseTwo.RepProjection
import CharTwo.SymbolOrbitRanksIndex
import CharTwo.PerpTorus

/-!
# The lattice of ordinary highest weights in Proposition 10.1

On the integral anti-invariant lattice the obstruction to membership in
(1 − w)P has exponent two. Test it on the fixed toral Lie algebra. The
test uses all tangent directions of the fixed torus scheme.
-/

namespace PhaseTwo.ManuscriptOrdinary
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions CharTwo.OrbitLattice
open _root_.PhaseTwo.Rep _root_.PhaseTwo.DefectGood
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}

section Lattice
variable {r : ℕ} (σ : Lattice r ≃ₗ[ℤ] Lattice r)

/-- The image of the integral difference after coefficient reduction. -/
def residues : Submodule (ZMod 2) (Fin r → ZMod 2) where
  carrier := Set.range (fun x : Lattice r => reduceLinear _ (x - σ x))
  zero_mem' := ⟨0,by dsimp only; rw [map_zero,sub_zero,map_zero]⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    refine ⟨x+y,?_⟩
    dsimp only
    rw [map_add,add_sub_add_comm,map_add]
  smul_mem' := by
    rintro k _ ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective k
    refine ⟨z • x,?_⟩
    dsimp only
    rw [map_smul,← smul_sub,map_smul,Int.cast_smul_eq_zsmul]

theorem integral_lift (hs : Function.Involutive σ) (a : Lattice r) (ha : σ a = -a)
    (h : reduceLinear _ a ∈ residues σ) : ∃ b, a = b - σ b := by
  obtain ⟨x,hx⟩ := h
  dsimp only at hx
  have h₁ : reduce (a - (x - σ x)) = 0 := by
    rw [← reduceLinear_apply,map_sub,hx,sub_self]
  obtain ⟨z,hz⟩ := (reduce_zero _).mp h₁
  have h₂ := congrArg σ hz
  rw [map_sub,map_sub,hs,ha,map_add] at h₂
  have h₃ : σ z = -z := by
    funext i
    have hv := congrFun h₂ i
    have hu := congrFun hz i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply] at hv hu ⊢
    omega
  refine ⟨x+z,?_⟩
  rw [map_add,h₃]
  exact (eq_add_of_sub_eq' hz).trans (by abel)

theorem detect (K : Type) [Field K] [CharP K 2] (a : Lattice r)
    (h : ∀ χ : Lattice r →+ K, (∀ b, χ (σ b) = χ b) → χ a = 0) :
    reduceLinear _ a ∈ residues σ := by
  by_contra hno
  obtain ⟨l,hl,hp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hno inferInstance
  let e := ZMod.castHom (dvd_refl 2) K
  let f := l.toAddMonoidHom.comp (reduceLinear (Fin r)).toAddMonoidHom
  have hc (b : Lattice r) : f (σ b) = f b := by
    apply Eq.symm
    rw [← sub_eq_zero,← map_sub]
    have hm : f (b - σ b) ∈ (residues σ).map l := ⟨_,⟨b,rfl⟩,rfl⟩
    rwa [hp,Submodule.mem_bot] at hm
  exact hl (e.injective ((h (e.toAddMonoidHom.comp f)
    (fun b => congrArg e (hc b))).trans (map_zero e).symm))

end Lattice

theorem toral_test (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (a : F.P) (ha : w a = -a) :
    (∀ v : toralFixed F n, F.T.dChar a v.val = 0) ↔ ∃ b, a = b - w b := by
  constructor
  · intro h
    have hw : Function.Involutive w := by
      intro b
      have h' := w.symm_apply_apply b
      rw [action_involutive hn (inv_eq_of_mul_eq_one_right (by rwa [← sq]))] at h'
      exact h'
    apply integral_lift w hw a ha
    apply detect w K
    intro χ he
    obtain ⟨v,hv,hχ⟩ := F.T.realizes_tangent χ
    obtain ⟨r,_⟩ := root_structure K G red F d
    have hy : localAd n v = v := by
      apply sub_eq_zero.mp
      apply F.T.dChar_detect (Submodule.sub_mem _ (toral_localAd_mem r hn hv) hv)
      intro b
      rw [map_sub,toral_localAd_char hn hi hv,hχ,hχ,he,sub_self]
    rw [← hχ]
    exact h ⟨v,hv,hy⟩
  rintro ⟨b,rfl⟩ v
  have ht := v.property.1
  have eq := toral_localAd_char hn hi ht b
  rw [v.property.2] at eq
  change F.T.differentialAt v.val ht (b - w b) = 0
  rw [map_sub,sub_eq_zero]
  exact eq

end
end PhaseTwo.ManuscriptOrdinary
