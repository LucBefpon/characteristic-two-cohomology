import PhaseTwo.SpanAlternatingOrbit

/-! # Half trace of a symplectic involution with alternating displacement -/

namespace PhaseTwo.Span
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {W : Submodule K G.lie} {x : Null G} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry


omit [IsAlgClosed K] in
theorem symmetric_sum {I : Type} [Fintype I] (u : I → I → K) (h : ∀ i j, u i j = u j i) :
    ∑ i, ∑ j, u i j = ∑ i, u i i := by
  classical
  let v := fun i j => u i j - if i = j then u i i else 0
  have he : ∀ i j, v i j = v j i := by
    intro i j
    by_cases hi : i = j
    · rw [hi]
    simp only [v,ite_eq_right hi,ite_eq_right (Ne.symm hi),h i j]
  have hz := alternating_sum v he (fun i => by simp [v])
  simpa only [v,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,sub_eq_zero]
    using hz

omit [IsAlgClosed K] in
theorem square_sum {I : Type} [Fintype I] (u : I → K) : (∑ i, u i)^2 = ∑ i, (u i)^2 := by
  simpa only [pow_two,Finset.sum_mul,Finset.mul_sum] using
    symmetric_sum (fun i j => u j * u i) (fun _ _ => mul_comm _ _)

variable {B : Block d W} {D : LongData B} (M : LongFrame D) {n : G.Point K}

theorem LongFrame.trace (hf : B.flat) (hn : n^2 = 1) (halt : ∀ g, D.pair g (n*g) = 0) :
    ∑ a : B.nodes, D.pair (M.j a) (n*M.i a) = (Fintype.card B.nodes : K) := by
  let f (x y : G.Point K) := D.pair x (n*y)
  have fs (x y) : f x y = f y x := D.symmetric_at hn _ _
  let u (a b : B.nodes) := f (M.j b) (M.i a) * f (M.j a) (M.i b) +
    f (M.i b) (M.i a) * f (M.j a) (M.j b)
  have he : ∀ a b, u a b = u b a := by
    intro a b
    unfold u
    rw [fs (M.i b) (M.i a),fs (M.j a) (M.j b),mul_comm (f (M.j b) _)]
  have h1 (a : B.nodes) : ∑ b, u a b = 1 := by
    have hx := M.resolve hf (n*M.j a) (n*M.i a)
    have hu : D.L (n*M.j a) (D.U (n*M.i a)) = 1 := by
      rw [D.L_mul,D.U_mul n,← localAd_mul,inv_mul_cancel,localAd_one,D.symmetric]
      exact (M.axis a).unit
    rw [← hu,hx]
    refine Finset.sum_congr rfl fun b _ => ?_
    change _ = _ * D.pair (n*M.j a) (M.i b) + _ * D.pair (n*M.j a) (M.j b)
    rw [D.move_pair n,D.move_pair n,inv_eq_of_mul_eq_one_right (by rwa [← pow_two])]
    rfl
  have hd (a : B.nodes) : u a a = D.pair (M.j a) (n*M.i a) ^ 2 := by
    simp only [u,f,halt,mul_zero,add_zero,pow_two]
  have hs := symmetric_sum u he
  simp only [h1,hd,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hs
  apply frobenius_inj K 2
  change (∑ a : B.nodes, D.pair (M.j a) (n*M.i a))^2 = (Fintype.card B.nodes : K)^2
  rw [square_sum,← hs]
  exact (show (Fintype.card B.nodes : K)^2 = _ from by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,one_pow] using
      square_sum (fun _ : B.nodes => (1 : K))).symm

def LongData.coefficient (D : LongData B) (i j : G.Point K) :=
  localOrbit (D.U j) (G.model.linear (D.L i))

def LongFrame.entry (a : B.nodes) := D.coefficient (M.j a) (M.i a)

theorem LongData.eval (D : LongData B) (i j g : G.Point K) :
    g.eval (D.coefficient i j) = D.pair i (g*j) := by
  rw [LongData.coefficient,localOrbit_eval,G.model.atVector_linear,LongData.pair,D.U_mul g]

theorem LongFrame.norm (a : B.nodes) : G.ε (M.entry a) = 1 := by
  have h := D.eval (M.j a) (M.i a) 1
  rw [Point.one_eval,Algebra.algebraMap_self_apply,one_mul,LongData.pair,D.symmetric,
    show D.L (M.i a) (D.U (M.j a)) = 1 from (M.axis a).unit] at h
  exact h

variable {red : G.Reductive} (P : Packet red d x) {C : Block d (orbitSpan x.val)}
  {R : LongData C} (T : LongFrame R)

include P in
theorem Packet.trace (hf : C.flat) {m : G.Point K} (hm : IsConj (expPoint red x).val m) :
    ∑ a : C.nodes, m.eval (T.entry a) = (Fintype.card C.nodes : K) := by
  have he : m^2 = 1 := by
    obtain ⟨g,hg⟩ := isConj_iff.mp hm
    rw [← hg]
    change (MulAut.conj g (expPoint red x).val)^2 = 1
    rw [← map_pow,(expPoint red x).property,map_one]
  simpa only [LongFrame.entry,R.eval] using T.trace hf he (P.alternating R hf hm)

end
end PhaseTwo.Span
