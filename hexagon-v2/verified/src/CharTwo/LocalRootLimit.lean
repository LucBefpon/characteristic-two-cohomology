import CharTwo.LocalAd
import CharTwo.LocalTorus
import CharTwo.LocalFace
import CharTwo.LocalSeparation

/-!
# Degeneration to nonzero root vectors

The integral functional attaining a unique maximum m supplies the
family tᵐ Ad(η(t)⁻¹) x on the punctured line. All its exponents are
nonnegative. Specialization at zero is the chosen weight component.
-/

namespace CharTwo.AffineGroup
noncomputable section
open CharTwo.Lattice CharTwo.Local
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {r : ℕ} (T : G.Torus r)

/-- A nonzero vector in an adjoint space of nonzero weight. -/
def Torus.RootVector (x : G.lie) : Prop :=
  x ≠ 0 ∧ ∃ a, a ≠ 0 ∧ T.Weight a x

/-- The Lie algebra of the centralizer of the torus is toral. -/
def Torus.SelfCentralizing : Prop :=
  ∀ x : G.lie, T.Weight 0 x → x ∈ subgroupLie T.τ.range

variable [CharP K 2] [Algebra.FiniteType K A]

def rootPoint (x : G.lie) (hx : G.rsq x = 0) : G.polyD.H →ₐ[K] K :=
  G.model.law.point x (G.model_zero x hx)

theorem rootPoint_cls (x : G.lie) (hx : G.rsq x = 0) (z : G.polyD.cycles) :
    rootPoint (G := G) x hx (G.polyD.cls z) = G.model.atVector x z.val := rfl

namespace Torus

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem scaled_sum {S : Finset (Lattice r)} {v : Lattice r → G.lie}
    (h : ∀ i ∈ S, T.Weight i (v i)) {η : Lattice r} {m : ℤ}
    (hm : ∀ i ∈ S, Lattice.pair i η ≤ m)
    (t : Kˣ) :
    ∑ i ∈ S, (t : K)^((m - Lattice.pair i η).toNat) • v i =
      ((t^m : Kˣ) : K) • localAd (T.τ (cocharacter η t)⁻¹) (∑ i ∈ S, v i) := by
  rw [map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h _ hi, character_inv,character_pair,smul_smul,← Units.val_pow_eq_pow_val,← zpow_natCast,
    Int.toNat_of_nonneg (sub_nonneg.mpr (hm i hi)),zpow_sub,Units.val_mul]

variable [Infinite K]

theorem extremal_limit {x : G.lie} (hx : G.rsq x = 0)
    {S : Finset (Lattice r)} {v : Lattice r → G.lie}
    (h : ∀ i ∈ S, T.Weight i (v i)) (hv : ∑ i ∈ S, v i = x)
    {η a : Lattice r} (ha : a ∈ S)
    (hm : ∀ i ∈ S, i ≠ a → Lattice.pair i η < Lattice.pair a η) :
    ∃ hy : G.rsq (v a) = 0, Nonempty (Degeneration (R := G.polyD.H) (K := K)
      (rootPoint x hx) (rootPoint (v a) hy)) := by
  let m := Lattice.pair a η
  let d (i : Lattice r) := (m - Lattice.pair i η).toNat
  have hmax (i) (hi : i ∈ S) : Lattice.pair i η ≤ m := by
    by_cases hn : i = a
    · subst i
      exact le_rfl
    exact (hm i hi hn).le
  have hmov (t : K) (ht : t ≠ 0) : ∃ (e : G.lie ≃ₗ[K] G.lie) (c : K),
      c ≠ 0 ∧ G.model.law.Scaled G.model.law e.toLinearMap c ∧
      ∑ i ∈ S, t^(d i) • v i = e x := by
    let u := Units.mk0 t ht
    let g := T.τ (cocharacter η u)⁻¹
    let c : K := ↑(u^m)
    have hc : c ≠ 0 := (u^m).ne_zero
    refine ⟨_, c, hc, localAd_scaled g c hc, ?_⟩
    exact (T.scaled_sum h hmax u).trans (congrArg (fun y => c • localAd g y) hv)
  have hz (t : K) (ht : t ≠ 0) : G.model.law.sq (∑ i ∈ S, t^(d i) • v i) = 0 := by
    obtain ⟨e,_,_,he,hx'⟩ := hmov t ht
    rw [hx']
    exact he.zero x (G.model_zero x hx)
  let C := G.model.law.face S v d hz
  have h₀ : C.w 0 = v a := by
    apply Law.face_zero hz ha
    · simp [d,m]
    · intro i hi hin
      dsimp only [d,m]
      have := hm i hi hin
      omega
  have h₁ : C.w 1 = x := (Law.face_one hz).trans hv
  have hy : G.rsq (v a) = 0 := (G.model_rsq (v a)).symm.trans (by
    rw [← h₀]
    exact C.zero 0)
  exact ⟨hy,⟨C.degeneration (G.model_zero x hx) (G.model_zero (v a) hy) h₀ h₁ hmov⟩⟩

theorem root_limit (hc : T.SelfCentralizing) {x : G.lie} (hx : G.rsq x = 0) (hn : x ≠ 0) :
    ∃ (y : G.lie) (hy : G.rsq y = 0), T.RootVector y ∧
      Nonempty (Degeneration (R := G.polyD.H) (K := K) (rootPoint x hx) (rootPoint y hy)) := by
  obtain ⟨S,v,h,hv⟩ := T.ad_expansion x
  have hs : ∃ i ∈ S, i ≠ 0 := by
    by_contra! hs
    have he : T.Weight 0 x := by
      intro t
      rw [← hv,map_sum,Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi => (hs i hi) ▸ (h i hi).1 t
    exact hn (T.tangent_sq_zero (hc x he) hx)
  obtain ⟨η,a,ha,hp,hm⟩ := exposes S hs
  obtain ⟨hy,hdeg⟩ := T.extremal_limit hx (fun i hi => (h i hi).1) hv ha hm
  have ha0 : a ≠ 0 := fun hz => by rw [hz,zero_pair] at hp; exact lt_irrefl _ hp
  exact ⟨_,hy,⟨(h a ha).2,a,ha0,(h a ha).1⟩,hdeg⟩

end Torus
end
end CharTwo.AffineGroup
