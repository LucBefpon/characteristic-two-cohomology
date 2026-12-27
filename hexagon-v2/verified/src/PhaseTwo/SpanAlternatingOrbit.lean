import PhaseTwo.SpanNoFlip

/-! # The alternating pairing vanishes on every translate of the orbit -/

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


variable {B : Block d W} {D : LongData B} {i : G.Point K}

theorem LongAxis.pos_ne (h : LongAxis D a i) : D.U i ≠ 0 := by
  intro he
  exact one_ne_zero (h.unit.symm.trans (by rw [D.symmetric,he,map_zero]))

theorem LongAxis.neg_ne (h : LongAxis D a i) : D.U (i*D.r.n) ≠ 0 :=
  fun he => one_ne_zero (h.unit.symm.trans (by rw [he,map_zero]))

theorem LongAxis.low (h : LongAxis D a i) {v : G.lie} (hw : F.T.Weight b v) (he : b ≠ -a) :
    D.L i v = 0 :=
  (smul_eq_zero.mp ((h.neg_proj v).symm.trans (d.weightProj_other he.symm hw))).resolve_right h.neg_ne

theorem LongAxis.high (h : LongAxis D a i) {v : G.lie} (hw : F.T.Weight b v) (he : b ≠ a) :
    D.L (i*D.r.n) v = 0 :=
  (smul_eq_zero.mp ((h.pos_proj v).symm.trans (d.weightProj_other he.symm hw))).resolve_right h.pos_ne

variable {red : G.Reductive} (P : Packet red d x) {C : Block d (orbitSpan x.val)} (R : LongData C)

def Packet.n := cascadeLift P.p P.cascade.sub

theorem Packet.n_spec : P.n^2 = 1 ∧ F.Implements P.n P.w.toLinearMap := by
  let := red.domain
  obtain ⟨_,hd⟩ := root_structure K G red F d
  exact cascadeLift_spec P.spaces hd P.cascade

theorem Packet.alternating_base (hf : C.flat) (g : G.Point K) : R.pair g (P.n*g) = 0 := by
  obtain ⟨M⟩ := long_frame R
  apply M.alternating hf P.n_spec.1 _ g
  rintro ⟨s,a⟩
  have ha := (C.node_iff.mp a.property).2
  have h := P.no_flip ha
  have h' : P.w (-a.val) ≠ a.val := by
    rw [map_neg]
    exact fun h' => h (neg_eq_iff_eq_neg.mp h')
  cases s
  · change R.L (M.i a*R.r.n) (R.U (P.n * (M.i a*R.r.n))) = 0
    rw [R.U_mul P.n]
    exact (M.axis a).high (P.n_spec.2.adjoint (M.axis a).neg) h'
  change R.L (M.i a) (R.U (P.n*M.i a)) = 0
  rw [R.U_mul P.n]
  exact (M.axis a).low (P.n_spec.2.adjoint (M.axis a).pos) h

include P in
theorem Packet.alternating (hf : C.flat) {m : G.Point K} (hm : IsConj (expPoint red x).val m)
    (g : G.Point K) : R.pair g (m*g) = 0 := by
  obtain ⟨u,h⟩ := isConj_iff.mp (P.group.symm.trans hm)
  change u * P.n * u⁻¹ = m at h
  rw [← h,mul_assoc,mul_assoc,show R.pair g (u * (P.n * (u⁻¹*g))) = R.pair (u⁻¹*g) (P.n * (u⁻¹*g)) by rw [R.move_pair,inv_inv]]
  exact P.alternating_base R hf _

end
end PhaseTwo.Span
