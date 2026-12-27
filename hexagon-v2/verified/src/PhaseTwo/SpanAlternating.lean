import PhaseTwo.SpanResolve

/-! # Transport of the alternating diagonal by the paired frame -/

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
theorem alternating_sum {I : Type} [Fintype I] (u : I → I → K) (h : ∀ i j, u i j = u j i)
    (hz : ∀ i, u i i = 0) : ∑ i, ∑ j, u i j = 0 := by
  classical
  suffices ∀ S : Finset I, ∑ i ∈ S, ∑ j ∈ S, u i j = 0 from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha,Finset.sum_add_distrib,hz,ih,zero_add,add_zero]
    rw [show ∑ i ∈ S, u i a = ∑ i ∈ S, u a i from Finset.sum_congr rfl fun i _ => h _ _,twice K]

variable {B : Block d W} {D : LongData B} {n : G.Point K} (M : LongFrame D)

def LongData.pair (D : LongData B) (i j : G.Point K) := D.L i (D.U j)

theorem LongData.flip_pair (D : LongData B) (i j : G.Point K) : D.pair i j = D.pair j i :=
  D.symmetric i j

theorem LongData.move_pair (D : LongData B) (g i j : G.Point K) :
    D.pair (g*i) j = D.pair i (g⁻¹*j) := by
  rw [LongData.pair,LongData.pair,D.L_mul,D.U_mul g⁻¹]

theorem LongData.symmetric_at (D : LongData B) (hn : n^2 = 1) (i j : G.Point K) :
    D.pair i (n*j) = D.pair j (n*i) := by
  rw [D.flip_pair,D.move_pair,inv_eq_of_mul_eq_one_right (by rwa [← pow_two])]

def LongFrame.side (s : Bool × B.nodes) := if s.1 then M.i s.2 else M.j s.2

def LongFrame.coeff (x : G.Point K) (s : Bool × B.nodes) := D.pair (M.side (!s.1,s.2)) x

theorem LongFrame.expand (hf : B.flat) (g i : G.Point K) :
    D.pair g i = ∑ s : Bool × B.nodes, M.coeff i s * D.pair g (M.side s) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib]
  exact M.resolve hf g i

theorem LongFrame.alternating (hf : B.flat) (hn : n^2 = 1)
    (hz : ∀ s, D.pair (M.side s) (n*M.side s) = 0) (x : G.Point K) :
    D.pair x (n*x) = 0 := by
  have he (g : G.Point K) : D.pair g (n*x) =
      ∑ s : Bool × B.nodes, M.coeff x s * D.pair g (n*M.side s) := by
    rw [D.symmetric_at hn,D.flip_pair x,M.expand hf (n*g) x]
    exact Finset.sum_congr rfl fun s _ => by rw [D.flip_pair,D.symmetric_at hn]
  rw [he x]
  let u (s t : Bool × B.nodes) := M.coeff x s * (M.coeff x t * D.pair (M.side s) (n*M.side t))
  refine Eq.trans ?_ (alternating_sum u ?_ ?_)
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [D.symmetric_at hn,he,Finset.mul_sum]
  · intro s t
    unfold u
    rw [D.symmetric_at hn,mul_left_comm]
  intro s
  unfold u
  rw [hz,mul_zero,mul_zero]

end
end PhaseTwo.Span
