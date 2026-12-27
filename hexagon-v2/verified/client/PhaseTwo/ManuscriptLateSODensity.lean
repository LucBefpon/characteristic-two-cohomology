import PhaseTwo.ManuscriptLateSOOpen

/-! # Corollary 12.4, density of one orthogonal orbit in each rank scheme -/
namespace PhaseTwo.ManuscriptLate.SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
open scoped Matrix
open Pf (Rect select Polys evaluation pointV)
open CharTwo.AffineGroup.Representation
attribute [local instance] Sp.finite
variable [CharP K 2]
variable [IsAlgClosed K]

theorem open_detect (z : Fin n → K) (hz : ∃ j, z j = 1) (f : Polys K n)
    (h : ∀ g : Sp.Mat n K, openTest g z ≠ 0 → test g r alt f = 0) :
    f ∈ Pf.rankIdeal K n r alt := by
  let G := Sp.group K n
  let R := Sp.Coord K n
  let red := Sp.reductive K n
  let := red.domain
  let := charP_of_injective_algebraMap (algebraMap K R).injective 2
  let g := Sp.points K n R G.generic
  let a := openTest g z
  let b := test g r alt f
  have h₁ (p : G.Point K) : p.eval a = openTest (Sp.points K n K p) z :=
    open_map p.eval g z
  have h₂ (p : G.Point K) : p.eval b = test (Sp.points K n K p) r alt f :=
    DFunLike.congr_fun (test_map p.eval g r alt) f
  have ha : a ≠ 0 := by
    obtain ⟨u,hu⟩ := open_nonzero z hz
    obtain ⟨p,rfl⟩ := (Sp.points K n K).surjective u
    rw [← h₁] at hu
    exact fun hh => hu (by rw [hh,map_zero])
  have hp : a*b = 0 := by
    apply G.separating_of_smooth red.smooth
    intro p
    rw [map_mul,map_zero,h₁,h₂]
    exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr (h _))
  have hb := (mul_eq_zero.mp hp).resolve_left ha
  apply detects
  intro u
  obtain ⟨p,rfl⟩ := (Sp.points K n K).surjective u
  rw [← h₂,hb,map_zero]

def Conjugate (T U : End n alt K) := ∃ g : End n alt K, Special g ∧ g * T = U * g

omit [IsAlgClosed K] in
theorem test_data (g : Sp.Mat n K) (r : ℕ) (alt : Bool) :
    test g r alt (K := K) =
      evaluation K (tensor (body g) (mask n r K)) ((body g).mulVec (flagVec alt n r K)) := by
  rw [test,sym,Sp.origin_mul,tensor_mask,vec_mask]
  rfl

theorem good_frame {g : Sp.Mat n K} (h : openTest g (probe alt n r K) ≠ 0) :
    Conjugate (reference alt n r K)
      (operator alt (tensor (body g) (mask n r K)) ((body g).mulVec (flagVec alt n r K))) := by
  simp only [openTest,Algebra.algebraMap_self_apply,probe] at h
  obtain ⟨hd,hq⟩ := mul_ne_zero_iff.mp h
  exact open_orbit (mask_alt n r K) anis_false flag_true (body_iso g)
    (isUnit_iff_ne_zero.mpr hd) hq

theorem dense_orbit (hr : 1 ≤ r) (hn : r ≤ n) (he : alt = true → Even r) (f : Polys K n)
    (h : ∀ (P : Mat n K) (v : Vec n K), RankPoint r alt P v →
      Conjugate (reference alt n r K) (operator alt P v) → evaluation K P v f = 0) :
    f ∈ locusIdeal K n r alt := by
  rw [rank_ideal]
  apply open_detect _ (probe_nonzero K hr hn he)
  intro g hg
  rw [test_data]
  apply h _ _ _ (good_frame hg)
  have hc := Sp.origin_rank g r
  rw [Sp.origin_mul] at hc
  have ht := Pf.point_cuts hc.1 hc.2.1 hc.2.2 alt
  rw [tensor_mask,vec_mask] at ht
  exact rank_point_iff.mpr ht

end
end PhaseTwo.ManuscriptLate.SO
