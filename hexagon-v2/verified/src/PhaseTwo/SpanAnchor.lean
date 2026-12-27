import PhaseTwo.SpanCoefficient

/-! # Evaluating on the orbit with the vertex adjoined -/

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


abbrev Tests (G : AffineGroup K A) := Option (G.Point K)

def point (n : G.Point K) : Tests G → G.Point K
  | none => 1
  | some g => g*n*g⁻¹

def ρ (n : G.Point K) : A →ₐ[K] (Tests G → K) :=
  AlgHom.pi fun y => (point n y).eval

def vertexEval (G : AffineGroup K A) : (Tests G → K) →ₐ[K] K :=
  Pi.evalAlgHom K (fun _ => K) none

variable {n : G.Point K} {v : G.lie} {f g : A}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem ρ_apply (n : G.Point K) (f : A) (y : Tests G) : ρ n f y = (point n y).eval f := rfl

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem ρ_none (n : G.Point K) (f : A) : ρ n f none = G.ε f := by
  rw [ρ_apply,point,Point.one_eval,Algebra.algebraMap_self_apply]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem ρ_vertex (n : G.Point K) : (vertexEval G).comp (ρ n) = G.ε := by
  ext x
  exact ρ_none n x

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem ρ_tangent (hv : v ∈ groupTangent n) (e : ρ n f = ρ n g) :
    v.val.lin f = v.val.lin g := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply hv
  rintro _ ⟨y,rfl⟩
  rw [map_sub]
  exact sub_eq_zero.mpr (congrFun e (some y))

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem jet_product (hv : v ∈ groupTangent n) (hf : G.ε f = 0) (hg : G.ε g ≠ 0)
    {u w : A} (hu : G.ε u = 0) (hw : G.ε w = 0) (e : ρ n (g*f) = ρ n (u*w)) :
    v.val.lin f = 0 := by
  have he := ρ_tangent hv e
  simp only [v.property _ _,hf,hu,hw,zero_mul,add_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hg

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem jet_local (hv : v ∈ groupTangent n) {u w : Tests G → K} (hu : u none = 0)
    (hw : w none = 0) (he : ρ n f = u*w)
    (lu : u ∈ localRange (ρ n) G.ε) (lw : w ∈ localRange (ρ n) G.ε) :
    v.val.lin f = 0 := by
  obtain ⟨a,ha,b,hb⟩ := lu
  obtain ⟨c,hc,d,hd⟩ := lw
  change ρ n b = ρ n a * u at hb
  change ρ n d = ρ n c * w at hd
  refine jet_product (u := b) (w := d) (g := a*c) hv ?_ ?_ ?_ ?_ ?_
  · rw [← ρ_none n,he,Pi.mul_apply,hu,zero_mul]
  · rw [map_mul]; exact mul_ne_zero ha hc
  · rw [← ρ_none n,hb,Pi.mul_apply,hu,mul_zero]
  · rw [← ρ_none n,hd,Pi.mul_apply,hw,mul_zero]
  rw [map_mul,map_mul,map_mul,he,hb,hd,mul_mul_mul_comm]

end
end PhaseTwo.Span
