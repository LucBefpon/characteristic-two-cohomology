import PhaseTwo.ResidualCocharSmith

/-!
# The interchange and inverted ranks

Use the index of the image of the difference operator on the dual
lattice, and equality of the two mod-two ranks by transposition.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A : Type} [Field K]
    [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}
 
open Module

open CharTwo.OrbitLattice

variable {Z : Type} [AddCommGroup Z] {I : Submodule ℤ Z} {a t : ℕ}

theorem split_index (f : Z ≃ₗ[ℤ] CharTwo.Lattice a × CharTwo.Lattice t)
    (hf : ∀ x : Z, x ∈ I ↔ ∃ y, (f x).2 = y+y) :
    Nat.card (Z ⧸ I) = 2^t := by
  let q := (reduceLinear (Fin t)).comp
    ((LinearMap.snd ℤ (CharTwo.Lattice a) (CharTwo.Lattice t)).comp f.toLinearMap)
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨y,rfl⟩ := reduce_surjective x
    obtain ⟨z,hz⟩ := f.surjective (0,y)
    exact ⟨z,by change reduce (f z).2 = _; rw [hz]⟩
  have hk : LinearMap.ker q = I := by
    ext z
    rw [LinearMap.mem_ker,hf]
    exact reduce_zero (f z).2
  let e := (Submodule.quotEquivOfEq _ _ hk.symm).trans (q.quotKerEquivOfSurjective hq)
  rw [Nat.card_congr e.toEquiv,Nat.card_fun,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,ZMod.card,Fintype.card_fin]

theorem indexed_split [Module.Free ℤ Z] [Module.Finite ℤ Z]
    (b : Basis (Fin s) ℤ Z) (h : ∀ z : Z, z+z ∈ I)
    (ha : a ≤ s) (hc : Nat.card (Z ⧸ I) = 2^(s-a)) :
    ∃ f : Z ≃ₗ[ℤ] CharTwo.Lattice a × CharTwo.Lattice (s-a),
      ∀ x : Z, x ∈ I ↔ ∃ y, (f x).2 = y+y := by
  obtain ⟨k,t,f,ht,hf⟩ := split_doubles b h
  have he : t = s-a := (Nat.pow_right_injective (by decide : 1 < 2))
    ((split_index f hf).symm.trans hc)
  have hk : k = a := by omega
  subst k
  subst t
  exact ⟨f,hf⟩

variable {hs : Function.Surjective π}

theorem Anti.coordinates (h : Anti F w n hs) (hw : Function.Involutive w) :
    ∃ e : CharTwo.Lattice s ≃ₗ[ℤ]
      CharTwo.Lattice (a_w w) × CharTwo.Lattice (s-a_w w),
      ∀ x : CharTwo.Lattice s,
        (∃ y : F.Y, y - dualMap w.toLinearMap y = dualMap π x) ↔ ∃ b, (e x).2 = b+b := by
  let v := dualW (F := F) w
  have hi : Function.Involutive v := dualW_involutive hw
  have ha : a_w w ≤ s := by
    rw [← h.dual_rank hw,← dualW_rank w]
    exact a_w_le_r_w _ hi
  have hc : Nat.card (↥(antiFixed v) ⧸ imageInAntiFixed v) = 2^(s-a_w w) :=
    (defect_card v hi).trans (by rw [show v = _ from rfl,h.dual_rank hw,dualW_rank])
  let j := h.dualEquiv hw
  let B := (Pi.basisFun ℤ (Fin s)).map j
  obtain ⟨f,hf⟩ := indexed_split B (two_smul_mem_imageInAntiFixed v) ha hc
  exact ⟨j.trans f,fun x => hf (j x)⟩

end
end PhaseTwo.Residual

