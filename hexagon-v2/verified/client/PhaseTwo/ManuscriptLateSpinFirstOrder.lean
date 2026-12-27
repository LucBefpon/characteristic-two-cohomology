import PhaseTwo.ManuscriptLateSpinMinor

/-! # Corollaries 12.4 and 12.5, first-order control of the vector kernel -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.ExtensionA204.IntegrationDischarge
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {n : ℕ} {alt : Bool} {α β : F.P} {a b : Slot n} {i j : Fin n}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
open CharTwo.Symbol PhaseTwo.Span
namespace Vector
variable (M : Vector d n alt) {x y : G.lie}

open Minors (Letter)
open CharTwo.ExtensionA204.ConcreteExamples
variable {r : ℕ} {p : Pf.Mat n K} {w : SO.Vec n K}
open CharTwo.AstraSprint.Lines
open Spin (parameter Cover equation)
open SO (RankPoint Locus locusIdeal)
open Pf (Polys evaluation)
open SO (Index Tail)
open Algebra.TensorProduct
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
open scoped TensorProduct
variable {z y' : G.Point R} {I J : Ideal R}

def good (z : G.Point R) (I : Ideal R) : Submodule K A :=
  (I.restrictScalars K).comap (z.eval.toLinearMap - (1 : G.Point R).eval.toLinearMap)

def Near (z : G.Point R) (I : Ideal R) : Prop := ∀ a ∈ G.m, z.eval a ∈ I

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem Near.mem (h : Near z I) (a : A) : z.eval a - (1 : G.Point R).eval a ∈ I := by
  have he := h _ (G.centered_mem a)
  rwa [centered_apply,map_sub,AlgHom.commutes,← Point.one_eval] at he

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem Near.product (hz : Near z I) (hy : Near y' J) (a : A) :
    (z*y').eval a - y'.eval a - z.eval a + (1 : G.Point R).eval a ∈ I * J := by
  let o := (1 : G.Point R).eval
  have hh (t : A ⊗[K] A) :
      productMap z.eval y'.eval t - productMap o y'.eval t -
      productMap z.eval o t + productMap o o t ∈ I * J := by
    induction t using TensorProduct.inductionOn with
    | add s t hs ht =>
      simp only [map_add,add_sub_add_comm]
      rw [add_add_add_comm]
      exact Ideal.add_mem _ hs ht
    | tmul u v =>
      simp only [productMap_apply_tmul]
      have h := Ideal.mul_mem_mul (hz.mem u) (hy.mem v)
      rw [sub_mul,mul_sub,mul_sub] at h
      convert h using 1
      unfold o
      ring
  have h := hh (G.Δ a)
  unfold o at h
  rwa [← Point.mul_eval,← Point.mul_eval,← Point.mul_eval,← Point.mul_eval,one_mul,
    mul_one,mul_one] at h

theorem jets (hz : M.vectorHom z = 1) (hp : M.minor ∈ good z I) :
    (good z I).map G.jetCovector = ⊤ := by
  let := G.finite_lie
  have hc (i j : Index n alt) : M.coeff i j ∈ good z I := by
    have he : M.atPoint z = M.atPoint (1 : G.Point R) := hz.trans M.at_one.symm
    change M.atPoint z i j - M.atPoint (1 : G.Point R) i j ∈ I
    rw [he,sub_self]
    exact I.zero_mem
  have he : ((good z I).map G.jetCovector).dualCoannihilator = ⊥ := by
    apply bot_unique
    intro x hx
    have hh := (Submodule.mem_dualCoannihilator x).mp hx
    have hp' (i j) : x.val.lin (M.coeff i j) = 0 :=
      hh _ (Submodule.mem_map.mpr ⟨_,hc i j,rfl⟩)
    apply M.detect
    · intro a b
      have h := hp' (.inl (Sp.place a)) (.inl (Sp.place (mate b)))
      rw [M.coeff_p] at h
      exact h
    · intro a
      by_cases h : alt = true
      · exact M.v_even h x a
      let j : Tail alt := ⟨0,by rw [ite_eq_right h]; decide⟩
      have he := hp' (.inr j) (.inl (Sp.place (mate a)))
      rw [M.coeff_w] at he
      exact he
    exact hh _ (Submodule.mem_map.mpr ⟨_,hp,M.minor_deriv⟩)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq
    (W := (good z I).map G.jetCovector),he,Submodule.dualAnnihilator_bot]

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
