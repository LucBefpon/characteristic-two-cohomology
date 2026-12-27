import PhaseTwo.ManuscriptEarlyFormsCell

/-! # The action of the square on the character line -/

namespace PhaseTwo.Manuscript.Forms
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P} {m n : ℤ}

namespace Match
variable (e : Match d E) (P : Pins E)
open Module.End
variable [Infinite L] {M : Type} [AddCommGroup M] [Module L M] {V : H.Representation M}
   {x y v : M} {φ ψ : Module.Dual L M} {σ : L}

def sign (L : Type) [Field L] (n : ℤ) : L := (((-1:Lˣ)^n : Lˣ) : L)

theorem sign_mul (L : Type) [Field L] (n : ℤ) : sign L n * sign L n = 1 := by
  rw [sign,← Units.val_mul,← mul_zpow,neg_mul_neg,one_mul,one_zpow,Units.val_one]

theorem sign_ne (L : Type) [Field L] (n : ℤ) : sign L n ≠ 0 :=
  Units.ne_zero _

omit [Infinite L] in
theorem sign_even {n : ℤ} (h : Even n) : sign L n = 1 := by
  obtain ⟨j,rfl⟩ := h
  rw [sign,zpow_add,Units.val_mul]
  exact sign_mul L j

omit [Infinite L] in
theorem sign_odd {n : ℤ} (h : Odd n) : sign L n = -1 := by
  obtain ⟨j,rfl⟩ := h
  rw [sign,zpow_add,zpow_one,Units.val_mul,Units.val_neg,Units.val_one]
  rw [show (((-1:Lˣ) ^ (2*j) : Lˣ) : L) = 1 from sign_even ⟨j,two_mul j⟩,one_mul]

theorem square_list (hv : v ∈ E.weights.eig V.onPoints (e.wt a)) (l : List d.cascade) :
    V.onPoints ((l.map fun i => D.T.τ (cocharacter (E.coroot (e.wt i.val)) (-1))).prod) v =
      sign L (l.map fun i => Lattice.pair a (d.coroot i.val)).sum • v := by
  induction l with
  | nil => simp [sign]
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,List.map_cons,List.sum_cons,map_mul,mul_apply_eq_comp,ih,
      map_smul, (E.eig_iff V).mp hv,character_pair,e.coroot _ (d.recursion.subset i.property)]
    rw [smul_smul,mul_comm,sign,sign,zpow_add,Units.val_mul]

theorem square_action [Infinite K] (hs : d.RootSupport) (hu : E.RootSupport)
    (hv : v ∈ E.weights.eig V.onPoints (e.wt a)) :
    V.onPoints (e.longest P * e.longest P) v = sign L (d.degree a) • v := by
  rw [e.square P hs hu,e.square_list hv,← List.sum_toFinset _ (d.ordered_nodup d.ordered),
    d.order_finset,Finset.sum_attach d.cascade (fun i => Lattice.pair a (d.coroot i)),
    ← d.degree_sum]

theorem inverse_action [Infinite K] (hs : d.RootSupport) (hu : E.RootSupport)
    (hv : v ∈ E.weights.eig V.onPoints (e.wt a)) :
    V.onPoints (e.longest P)⁻¹ v = sign L (d.degree a) • V.onPoints (e.longest P) v := by
  have h := congrArg (V.onPoints (e.longest P)⁻¹) (e.square_action P hs hu hv)
  rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel_left,map_smul] at h
  rw [h,smul_smul,sign_mul,one_smul]

end Match

end
end PhaseTwo.Manuscript.Forms
