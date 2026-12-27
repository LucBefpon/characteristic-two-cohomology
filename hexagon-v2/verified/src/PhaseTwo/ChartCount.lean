import PhaseTwo.ChartGroup
import PhaseTwo.ChartModel

/-!
# Dimension of the affine factor in the group chart

The restriction of characters to the inverted torus is injective on
the anti-invariant lattice and its image there contains every double.
This computes the rank integrally, without assuming a direct splitting
of the two integral eigenspaces.
-/
namespace PhaseTwo.Chart
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open PhaseTwo.Multiplicity PhaseTwo.Rep PhaseTwo.Residual
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B R D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra K D] {G : AffineGroup K A} {N : AffineGroup K B}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.Orbit
variable [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}

open Module

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem anti_rank (h : Anti F w n hs) (hw : Function.Involutive w) : s = r_w w := by
  let a := π.domRestrict (antiFixed w)
  have ha : Function.Injective a := by
    apply (injective_iff_map_eq_zero _).mpr
    intro b hb
    have h₁ := (h.kernel b.val).mp hb
    have he := h₁.symm.trans ((mem_antiFixed w b.val).mp b.property)
    apply Subtype.ext
    ext i
    have e : b.val i = -b.val i := congrFun he i
    change b.val i = 0
    omega
  obtain ⟨j,hj⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let b := (j - w.toLinearMap.comp j).codRestrict (antiFixed w)
    (fun x => sub_apply_mem_antiFixed w hw (j x))
  have he (x : CharTwo.Lattice s) : a (b x) = x+x := by
    have hw' : π (w (j x)) = -π (j x) := by
      rw [eq_neg_iff_add_eq_zero,← map_add,h.kernel,map_add,hw,add_comm]
    change π (j x - w (j x)) = _
    rw [map_sub,hw',sub_neg_eq_add,show π (j x) = x from LinearMap.congr_fun hj x]
  have hb : Function.Injective b := by
    intro x y e
    have he' : x+x = y+y := (he x).symm.trans ((congrArg a e).trans (he y))
    ext i
    have h' : x i + x i = y i + y i := congrFun he' i
    omega
  have hr : finrank ℤ (CharTwo.Lattice s) = s := (finrank_pi ℤ).trans (Fintype.card_fin s)
  exact le_antisymm (hr ▸ LinearMap.finrank_le_finrank_of_injective hb)
    ((LinearMap.finrank_le_finrank_of_injective ha).trans_eq hr)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem count (h : Anti F w n hs) (hw : WeylInvolution d w) :
    Fintype.card (↥(movedOrbits d w) ⊕ Fin s) = p_w d w + r_w w := by
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin,
    movedOrbits_card_eq_p_w d hw.involutive hw.signed_mem,anti_rank h hw.involutive]

variable {C : Type} [CommRing C] [Algebra K C] {x : A →ₐ[K] K} {p : C →ₐ[K] K}
    {ι : Type} [Fintype ι] {r m : ℕ}

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem count_model (h : ModelAt x (originAt p ι r))
    (hc : Fintype.card (ι ⊕ Fin r) = m) :
    ModelAt x (Multiplicity.origin p m) := by
  let e := Fintype.equivFinOfCardEq hc
  apply h.source_equiv ((MvPolynomial.renameEquiv C e).restrictScalars K)
  apply poly_ext
  · intro b
    change Multiplicity.origin p m (MvPolynomial.renameEquiv C e (MvPolynomial.C b)) =
      poly p (0 : ι ⊕ Fin r → K) (MvPolynomial.C b)
    rw [MvPolynomial.renameEquiv_apply,MvPolynomial.rename_C,origin_C,poly_C]
  intro i
  change Multiplicity.origin p m (MvPolynomial.renameEquiv C e (MvPolynomial.X i)) =
    poly p (0 : ι ⊕ Fin r → K) (MvPolynomial.X i)
  rw [MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X,origin_X,poly_X,Pi.zero_apply]

end
end PhaseTwo.Chart
