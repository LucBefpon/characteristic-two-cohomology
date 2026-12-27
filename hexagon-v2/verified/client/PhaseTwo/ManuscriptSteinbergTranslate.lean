import PhaseTwo.ManuscriptSteinbergNormal

/-! # The lower Borel functional on the cyclic span of a principal determinant -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

open CharTwo.Symbol
namespace BigCell

theorem normalize (t : TorusPoints K F.rank) {u : G.Point K} (hu : u ∈ lower d) :
    F.T.τ t * u * (F.T.τ t)⁻¹ ∈ lower d := by
  unfold lower at hu
  induction hu using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨a,ha,q,z,rfl⟩ := hx
    rw [q.scales]
    exact lower_parameter d ha q _
  | one => rw [mul_one,mul_inv_cancel]; exact (lower d).one_mem
  | mul x y _ _ hx hy =>
    have hm := (lower d).mul_mem hx hy
    simpa only [mul_assoc,inv_mul_cancel_left] using hm

variable [Infinite K] [Algebra.FiniteType K A] [IsDomain A]
  {a : F.P} {x : A}

theorem Principal.left (h : Principal d a x) (g : Geometry d) (u : G.Point K)
    (hu : u ∈ lower d) (t : TorusPoints K F.rank) :
    G.regularL (u * F.T.τ t)⁻¹ x = (character a t : K) • x := by
  apply sub_eq_zero.mp
  apply dense g
  intro y hy s v hv
  rw [map_sub,map_smul,smul_eq_mul,h y hy s v hv,← G.regular_apply,
    G.regular_left,inv_inv,G.regular_apply]
  have he : u * F.T.τ t * (y * F.T.τ s * v) =
      u * (F.T.τ t * y * (F.T.τ t)⁻¹) * F.T.τ (t*s) * v := by
    rw [map_mul]
    group
  rw [he,h _ ((lower d).mul_mem hu (normalize t hy)) _ _ hv,character_mul,Units.val_mul,sub_self]

theorem Principal.functional (h : Principal d a x) (g : Geometry d) (u : G.Point K)
    (hu : u ∈ lower d) (t : TorusPoints K F.rank) {y : A} (hy : y ∈ cyclic G x) :
    (u * F.T.τ t).eval y = (character a t : K) * G.ε y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v,rfl⟩ := hy
    change G.regular (G.regularR v x) (u * F.T.τ t) = (character a t : K) * G.ε (G.regularR v x)
    rw [G.regular_right,← G.regular_one,G.regular_right,one_mul]
    have he := congrArg v.eval (h.left g u hu t)
    rw [← G.regular_apply,G.regular_left,inv_inv,map_smul,smul_eq_mul] at he
    exact he
  | zero => rw [map_zero,map_zero,mul_zero]
  | add y z _ _ hy hz => rw [map_add,map_add,hy,hz,mul_add]
  | smul c y _ hy => rw [map_smul,map_smul,hy,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem Principal.fixed (h : Principal d a x) (g : Geometry d) {y : A} (hy : y ∈ cyclic G x)
    (hu : ∀ v ∈ upper d, G.regularR v y = y) : y = G.ε y • x := by
  apply sub_eq_zero.mp
  apply dense g
  intro u hh t v hv
  rw [map_sub,map_smul,smul_eq_mul,h u hh t v hv,← G.regular_apply,
    ← G.regular_right,hu v hv,G.regular_apply,h.functional g u hh t hy,mul_comm,sub_self]


end BigCell

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
