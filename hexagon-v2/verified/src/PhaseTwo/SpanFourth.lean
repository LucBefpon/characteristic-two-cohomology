import PhaseTwo.SpanOpposite
import PhaseTwo.SpanProjection

/-! # Bilateral fourth powers on the anchored involution orbit -/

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


variable {red : G.Reductive} (P : Packet red d x) {f : A} {m n : G.Point K}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem point_on (n : G.Point K) (y : Tests G) : OnOrbit n (point n y) := by
  cases y with
  | none => exact .inl rfl
  | some g => exact .inr (isConj_iff.mpr ⟨g,rfl⟩)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem OnOrbit.opp (h : OnOrbit n m) (w : d.Representative) (hn : n^2 = 1) :
    OnOrbit n (oppPoint w m) := by
  rcases h with rfl|h
  · exact .inl (by rw [oppPoint,inv_one,mul_one,mul_inv_cancel])
  obtain ⟨g,rfl⟩ := isConj_iff.mp h
  refine .inr (isConj_iff.mpr ⟨w.n*g,?_⟩)
  rw [oppPoint,mul_inv_rev (g*n),mul_inv_rev g n,inv_inv,show n⁻¹ = n from inv_eq_of_mul_eq_one_right (by rwa [← pow_two])]
  group

include P in
theorem Packet.fourth_left (he : Fourth d (orbitSpan x.val) lam) (hd : d.Dominant lam)
    (hf : F.Minor lam f) {g : G.Point K} (hg : OnOrbit (expPoint red x).val g) :
    ∃ r : A, ∀ y : G.Point K, (g*y).eval f * (y.eval f)^3 = (y.eval r)^4 := by
  let := red.domain
  obtain ⟨rank,hnd⟩ := root_structure K G red F d
  let w := (rank.spaces hnd).longestRepresentative rank.central
  have o := (rank.spaces hnd).opposition rank.central
  obtain ⟨r,hr⟩ := P.fourth (he.opposite w o (orbit_stable _)) (dominant_star red F d hd)
    (opposite_minor w red hd hf) (hg.opp w (expPoint red x).property)
  refine ⟨oppFunction w r,fun y => ?_⟩
  have h := congrArg (oppPoint w y).eval hr
  rw [map_mul,map_pow,map_pow,← G.regular_apply,G.regular_right,G.regular_apply,
    opp_eval,opp_mul,opp_twice,opp_twice,opp_eval,opp_twice] at h
  rw [opp_eval]
  exact h

def kernel4 (f : A) (u v : G.Point K) := (u*v).eval f * (u.eval f)^3 * (v.eval f)^3

include P in
theorem Packet.fourth_right_value (he : Fourth d (orbitSpan x.val) lam) (hd : d.Dominant lam)
    (hf : F.Minor lam f) (y : Tests G) :
    ∃ r : A, ∀ z, (ρ (expPoint red x).val r z)^4 =
      kernel4 f (point (expPoint red x).val z) (point (expPoint red x).val y) := by
  let n := (expPoint red x).val
  obtain ⟨r,hr⟩ := P.fourth he hd hf (point_on n y)
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq ((point n y).eval f ^ 3) (by decide : 0 < 4)
  refine ⟨c • r,fun z => ?_⟩
  rw [ρ_apply,map_smul,smul_eq_mul,mul_pow,hc,← map_pow _ r 4,← hr,map_mul,map_pow,
    ← G.regular_apply (G.regularR _ _),G.regular_right,G.regular_apply,kernel4,mul_comm]
 
include P in
theorem Packet.fourth_left_value (he : Fourth d (orbitSpan x.val) lam) (hd : d.Dominant lam)
    (hf : F.Minor lam f) (z : Tests G) :
    ∃ r : A, ∀ y, (ρ (expPoint red x).val r y)^4 =
      kernel4 f (point (expPoint red x).val z) (point (expPoint red x).val y) := by
  let n := (expPoint red x).val
  obtain ⟨r,hr⟩ := P.fourth_left he hd hf (point_on n z)
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq ((point n z).eval f ^ 3) (by decide : 0 < 4)
  refine ⟨c • r,fun y => ?_⟩
  rw [ρ_apply,map_smul,smul_eq_mul,mul_pow,hc,← hr,kernel4]
  ring

end
end PhaseTwo.Span
