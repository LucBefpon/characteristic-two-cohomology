import PhaseTwo.SpanProbeFamily

/-! # Quadratic equations for short-root coordinates on an orbit -/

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


variable {B : Block d W} {D : LineData B} {H : Subgroup (G.Point K)} {n : G.Point K}

structure Samples (D : LineData B) (H : Subgroup (G.Point K)) (n : G.Point K) where
  g : Tests G → G.Point K
  t : Tests G → K
  k : Tests G → G.Point K
  zero : t none = 0
  mem : ∀ y, k y ∈ H
  quiet : H ≤ B.quiet
  law : ∀ y, point n y = g y * D.r.plus.u (t y) * (g y)⁻¹ * k y

theorem samples {red : G.Reductive} (P : Packet red d x) {B : Block d (orbitSpan x.val)}
    (D : LineData B) (hn : ¬ B.flat) (hk : Away B H) (hq : H ≤ B.quiet) :
    Nonempty (Samples D H (expPoint red x).val) := by
  have h := P.single D hn hk
  unfold Single at h
  choose g t k hmem he using h
  refine ⟨⟨(Option.elim · 1 g), (Option.elim · 0 t), (Option.elim · 1 k), rfl,?_,hq,?_⟩⟩
  · rintro (_|i)
    · exact H.one_mem
    exact hmem i
  rintro (_|i)
  · change (1 : G.Point K) = 1 * D.r.plus.u 0 * 1⁻¹ * 1
    rw [D.r.plus.zero,inv_one,one_mul,one_mul,one_mul]
  exact he i

variable (S : Samples D H n)

def Samples.X (y : Tests G) := S.t y • D.U (S.g y)
def Samples.z (i : G.Point K) (y : Tests G) := D.L i (S.X y)

theorem Samples.mem_core (y : Tests G) : S.X y ∈ B.core :=
  B.core.smul_mem _ (D.U_mem _)

theorem Samples.zero_z (i : G.Point K) : S.z i none = 0 := by
  rw [Samples.z,Samples.X,S.zero,zero_smul,map_zero]

theorem Samples.expansion (i : G.Point K) (y : Tests G) :
    localAd (point n y) (D.U i) - D.U i =
      G.model.ad (S.X y) (D.U i) + S.z i y • S.X y := by
  rw [S.law,localAd_mul,S.quiet (S.mem y) _ (D.U_mem i)]
  exact D.translate _ _ _

theorem Samples.matrix_eq (i j : G.Point K) (y : Tests G) :
    ρ n (matrix (D.U i) (D.L j)) y =
      D.L j (G.model.ad (S.X y) (D.U i)) + S.z i y * S.z j y := by
  rw [ρ_apply,matrix_eval,S.expansion,map_add,map_smul,smul_eq_mul]
  rfl

theorem Samples.square (i : G.Point K) : (S.z i)^2 ∈ (ρ n).range := by
  refine ⟨matrix (D.U i) (D.L i),?_⟩
  change ρ n _ = _
  funext y
  rw [S.matrix_eq,D.diagonal i (S.mem_core y),zero_add,Pi.pow_apply,pow_two]

def Detect (D : LineData B) : Prop :=
  ∃ (i j : G.Point K) (c : K), c ≠ 0 ∧
    ∀ v : G.lie, D.L j (G.model.ad v (D.U i)) = c * D.φ v

theorem Samples.quadratic (h : Detect D) : QuadraticData (ρ n) (vertexEval G) S.z := by
  obtain ⟨i,j,c,hc,he⟩ := h
  refine ⟨S.zero_z,fun k => ⟨c⁻¹ • matrix (D.U (k*i)) (D.L (k*j)),-c⁻¹,k*i,k*j,?_⟩⟩
  funext y
  rw [map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,Pi.mul_apply,S.matrix_eq,D.L_ad,he,
    smul_eq_mul,smul_eq_mul,mul_add,inv_mul_cancel_left₀ hc,neg_mul,add_neg_cancel_right]
  rfl

theorem Samples.regular (h : Detect D) (i : G.Point K) : S.z i ∈ localRange (ρ n) G.ε := by
  let _ := G.finite_lie
  let _ : CharP (Tests G → K) 2 := charP_of_injective_ringHom (algebraMap K _).injective 2
  have h' := (S.quadratic h).local S.square (finite_coords D.L S.X) i
  rwa [ρ_vertex] at h'

def Samples.vanishes : Prop :=
  ∀ v ∈ groupTangent n, ∀ i j, ρ n (matrix (D.U i) (D.L j)) = S.z i * S.z j →
    v.val.lin (matrix (D.U i) (D.L j)) = 0

theorem Samples.detect_vanishes (h : Detect D) : S.vanishes :=
  fun _ hv i j he => jet_local hv (S.zero_z i) (S.zero_z j) he (S.regular h i) (S.regular h j)

end
end PhaseTwo.Span
