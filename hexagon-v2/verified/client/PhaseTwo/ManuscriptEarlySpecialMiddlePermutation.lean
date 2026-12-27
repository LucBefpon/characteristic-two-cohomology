import PhaseTwo.ManuscriptEarlySpecialMiddleEnum

/-! # Permutation translates of the middle minor -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

variable {s : ℕ}

omit [IsAlgClosed K] in
theorem z_permutation (σ : Equiv.Perm (I n)) (i j : I n) :
    (onN K n).act (permPt K σ⁻¹) (z K n i j) = z K n (σ i) (σ j) := by
  rw [z_act,map_inv,permPt,MulEquiv.apply_symm_apply,permMat_inv,inv_inv]
  have he (k : I n) : j = σ⁻¹ k ↔ σ j = k := Equiv.eq_symm_apply σ
  rw [Finset.sum_eq_single (σ i)]
  · simp only [permMat_apply,one_mul,he,ite_smul,one_smul,
      zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  · intro k _ hk
    simp [permMat_apply,hk]
  · simp

theorem minor_move (h : 2*s = n+1) {a : Finset (I n)} (ha : a.card = s)
    (σ : Equiv.Perm (I n)) (hb : ∀ i, σ (back n s i) ∈ a)
    (hf : ∀ i, σ (front n s i) ∉ a) :
    (onN K n).act (permPt K σ⁻¹) (minorN K n s) = middle K h ha := by
  apply cone_ext
  intro x
  let ρ := (coneEval x.val x.property).comp ((onN K n).act (permPt K σ⁻¹))
  let Y := tangent K n x.val
  have hz : (coneEval x.val x.property).toRingHom.mapMatrix (Matrix.of (z K n)) = Y := by
    ext i j
    exact z_eval K n x.val x.property i j
  have he : ρ.toRingHom.mapMatrix (Matrix.of (z K n)) = Y.submatrix σ σ := by
    ext i j
    change coneEval x.val x.property ((onN K n).act _ (z K n i j)) = _
    rw [z_permutation,z_eval]
    rfl
  have hc : Fintype.card (Prefix n s) = s := by rw [Fintype.card_coe,initial_card (by omega)]
  refine (corner_map s _ ρ.toRingHom).trans (Eq.trans ?_
    (mixed_map h _ ha ha (coneEval x.val x.property).toRingHom).symm)
  rw [he,hz,lowerLeft,Matrix.submatrix_submatrix]
  exact as_middle h Y ha hc (σ.injective.comp back_injective)
    (σ.injective.comp Subtype.val_injective) hb hf

omit [NeZero n] in
theorem prefix_card (h : 2*s = n+1) : (initial n s).card = s :=
  initial_card (by omega)

theorem permuted_middle (h : 2*s = n+1) (σ : Equiv.Perm (I n)) :
    ∃ (a : Finset (I n)) (ha : a.card = s),
      (onN K n).act (permPt K σ) (minorN K n s) = middle K h ha := by
  let a := (initial n s)ᶜ.map σ.symm.toEmbedding
  have ha : a.card = s := by rw [Finset.card_map,compl_card h (prefix_card h)]
  refine ⟨a,ha,?_⟩
  have he := minor_move K h ha σ⁻¹
  rw [inv_inv] at he
  refine he (fun i => ?_) (fun i => ?_)
  · exact Finset.mem_map.mpr ⟨_,Finset.mem_compl.mpr (fun hi =>
      (rev_out h.le (mem_initial.mp i.property)).not_gt (mem_initial.mp hi)),rfl⟩
  intro hi
  obtain ⟨j,hj,hji⟩ := Finset.mem_map.mp hi
  exact Finset.mem_compl.mp hj ((σ.symm.injective hji).symm ▸ i.property)

theorem middle_permuted (h : 2*s = n+1) {a : Finset (I n)} (ha : a.card = s) :
    ∃ σ : Equiv.Perm (I n), (onN K n).act (permPt K σ) (minorN K n s) = middle K h ha := by
  let e := Fintype.equivOfCardEq (α := ↥((initial n s)ᶜ : Finset (I n))) (β := ↥a)
    (by rw [Fintype.card_coe,Fintype.card_coe,compl_card h (prefix_card h),ha])
  exact ⟨_,minor_move K h ha e.extendSubtype
    (fun i => e.extendSubtype_mem _ (Finset.mem_compl.mpr (fun hi =>
      (rev_out h.le (mem_initial.mp i.property)).not_gt (mem_initial.mp hi))))
    (fun i => e.extendSubtype_not_mem _ (fun hi => Finset.mem_compl.mp hi i.property))⟩

end
end PhaseTwo.Manuscript.Special
