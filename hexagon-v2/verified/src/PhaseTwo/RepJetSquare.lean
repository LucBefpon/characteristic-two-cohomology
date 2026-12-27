import PhaseTwo.RepJetPair

/-!
# Fixed directions supplied by commutators

A velocity in the image of `1 + Ad n` whose restricted square vanishes
has a centralizing lift to order two, namely the commutator lift itself.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.Local.Jet CharTwo.Symbol.Jets Polynomial

omit [CharP K 2] [IsAlgClosed K] in
theorem jet_ext {u v : CoeffRing K} (h : ∀ i : Fin 3, component i u = component i v) :
    u = v := by
  rw [← cut_repr u,← cut_repr v]
  apply cut_eq_iff.mpr
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_sub]
  exact sub_eq_zero.mpr (h ⟨i,hi⟩)

omit [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem jet_square {g : G.Point (CoeffRing K)} {v : G.lie}
    (hg : term G 0 g.eval.toLinearMap = 1) (hv : term G 1 g.eval.toLinearMap = v.val)
    (hs : G.rsq v = 0) : g * g = 1 := by
  have hself : ∀ a : G.Dual, a + a = 0 := by
    intro a
    apply Dual.ext
    intro z
    exact CharTwo.add_self_eq_zero _
  have ht : ∀ i : Fin 3, term G i (g * g).eval.toLinearMap =
      term G i (1 : G.Point (CoeffRing K)).eval.toLinearMap := by
    intro i
    fin_cases i
    · change term G 0 (g * g).eval.toLinearMap = _
      rw [Point.mul_lin,conv_const,hg,one_mul]
      apply Dual.ext
      intro a
      change G.ε a = component 0 (algebraMap K (CoeffRing K) (G.ε a))
      rw [component_scalar,ite_eq_left (by decide)]
    · change term G 1 (g * g).eval.toLinearMap = _
      rw [Point.mul_lin,conv_first,hg,one_mul,mul_one,hself]
      apply Dual.ext
      intro a
      change 0 = component 1 (algebraMap K (CoeffRing K) (G.ε a))
      rw [component_scalar,ite_eq_right (by decide)]
    · have hsq : v.val * v.val = 0 := congrArg Subtype.val hs
      change term G 2 (g * g).eval.toLinearMap = _
      rw [Point.mul_lin,conv_second,hg,hv,one_mul,mul_one,hsq,zero_add,hself]
      apply Dual.ext
      intro a
      change 0 = component 2 (algebraMap K (CoeffRing K) (G.ε a))
      rw [component_scalar,ite_eq_right (by decide)]
  apply Point.ext
  apply AlgHom.ext
  intro a
  apply jet_ext
  intro i
  exact congrArg (fun b : G.Dual => b.lin a) (ht i)

theorem diffOp_ad_zero (red : G.Reductive) (x : Null G) (u : G.lie)
    (h : G.rsq (diffOp (expPoint red x).val u) = 0) :
    G.model.ad x.val (diffOp (expPoint red x).val u) = 0 := by
  let n := (expPoint red x).val
  have hn : n ^ 2 = 1 := (expPoint red x).property
  obtain ⟨k,hk0,hk1⟩ := tangent_jet G red.smooth u
  let g := commJet k n
  have hg0 : term G 0 g.eval.toLinearMap = 1 := commJet_term0 hn hk0
  have hg1 : term G 1 g.eval.toLinearMap = (diffOp n u).val := commJet_term1 hn hk0 hk1
  apply centralizing_jet red x hg1
  have hbn : (base (CoeffRing K) n)⁻¹ = base (CoeffRing K) n := by
    rw [← base_inv,inv_eq_of_mul_eq_one_right (show n * n = 1 by rwa [← sq])]
  have hbn2 : base (CoeffRing K) n * base (CoeffRing K) n = 1 := by
    nth_rw 1 [← hbn]
    exact inv_mul_cancel _
  have hinv : base (CoeffRing K) n * g⁻¹ * base (CoeffRing K) n = g := by
    unfold g commJet
    rw [mul_inv_rev,mul_inv_rev,mul_inv_rev,inv_inv,hbn]
    simp only [mul_assoc,← mul_assoc (base (CoeffRing K) n) (base (CoeffRing K) n),hbn2,one_mul]
  apply mul_right_cancel (b := base (CoeffRing K) n)
  change g * base (CoeffRing K) n * g⁻¹ * base (CoeffRing K) n =
    base (CoeffRing K) n * base (CoeffRing K) n
  rw [mul_assoc g,mul_assoc g,hinv,hbn2]
  exact jet_square hg0 hg1 h


end PhaseTwo.Rep
