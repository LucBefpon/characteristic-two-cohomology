import PhaseTwo.SpanKernel
import PhaseTwo.SpanRooted

/-! # The diagonal of the fourth-root kernel has zero first derivative -/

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


variable {red : G.Reductive} (P : Packet red d x) {f : A} {n : G.Point K} {v : G.lie}

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem vertex_diagonal {S : Finset (A × A)} {u w : A × A → A} (hf : G.ε f = 1)
    (h : ∀ y z, kernel4 f (point n y) (point n z) =
      (∑ i ∈ S, ρ n (u i) y * ρ n (w i) z)^4) (hv : v ∈ groupTangent n) :
    Stationary v (∑ i ∈ S, u i*w i) := by
  obtain ⟨hu,hw⟩ := axes4 hf h
  constructor
  · have he := congrFun hu none
    rw [ρ_none,ρ_none,hf] at he
    simpa only [map_sum,map_mul,map_smul,smul_eq_mul] using he.symm
  have h₁ := ρ_tangent hv hu
  have h₂ := ρ_tangent hv hw
  simp only [map_sum,map_smul,smul_eq_mul] at h₁ h₂
  simp only [map_sum,v.property _ _,Finset.sum_add_distrib]
  rw [← h₁,← h₂,twice K]

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem diagonal4 {S : Finset (A × A)} {u w : A × A → A} (hf : G.ε f = 1)
    (h : ∀ y z, kernel4 f (point n y) (point n z) =
      (∑ i ∈ S, ρ n (u i) y * ρ n (w i) z)^4) (hn : n^2 = 1)
    {m : G.Point K} (hm : IsConj n m) :
    m.eval f * (m.eval f)^2 = (m.eval (∑ i ∈ S, u i*w i))^2 := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp hm
  have hy : point n (some g) * point n (some g) = 1 := by
    change MulAut.conj g n * MulAut.conj g n = 1
    rw [← pow_two,← map_pow,hn,map_one]
  have H := h (some g) (some g)
  rw [kernel4,hy,Point.one_eval,Algebra.algebraMap_self_apply,hf,one_mul,← pow_two,
    show 4 = (2 : ℕ)*2 from rfl,pow_mul] at H
  have he : (point n (some g)).eval f ^3 = (∑ i ∈ S, ρ n (u i) (some g) * ρ n (w i) (some g))^2 :=
    frobenius_inj K 2 H
  rw [mul_comm,← pow_succ]
  simpa only [ρ_apply,point,map_sum,map_mul] using he

include P in
theorem Packet.rooted (he : Fourth d (orbitSpan x.val) lam) (hd : d.Dominant lam)
    (hf : F.Minor lam f) (hv : AtVertex red x v F) (hz : F.T.dChar lam v = 0) :
    Rooted (expPoint red x).val v f := by
  obtain ⟨S,u,w,h⟩ := P.kernel4_expansion he hd hf
  have hd' := eigen_evaluate hf.torus
  have hs : Stationary v f := by
    refine ⟨hf.norm,?_⟩
    have hl : F.T.dChar (-lam) v = v.val.lin f := by
      apply F.T.dChar_eq hv.toral
      intro t
      rw [hd',hf.norm,mul_one]
    rw [← hl,F.T.dChar_neg hv.toral,hz,neg_zero]
  exact ⟨f,_,hs,vertex_diagonal hf.norm h hv.tangent,
    fun _ hm => diagonal4 hf.norm h (expPoint red x).property hm⟩

omit [Algebra.FiniteType K A] in
theorem Recorded.zero (d : F.Data) (n : G.Point K) (ht : v ∈ subgroupLie F.T.τ.range) :
    Recorded d n v 0 := by
  refine ⟨fun _ _ => by rw [zero_pair]; exact ⟨0,by simp⟩,F.T.dChar_zero ht,1,
    ⟨?_,?_⟩,map_one _,Rooted.one _ _⟩
  · intro t
    change G.rightPull _ (1 : A) = _
    rw [map_one,character_zero,Units.val_one,one_smul]
  intro _ _ q
  have hh := field_product q.vector (1 : A) 1
  rw [one_mul,one_mul,add_comm] at hh
  exact (add_eq_left.mp hh.symm)

theorem EvenWeight.log (he : EvenWeight d lam) (red : G.Reductive) (hd : d.Dominant lam)
    (hf : F.Minor lam f) : LogWeight d (-lam) f := by
  let := red.domain
  obtain ⟨r,hm⟩ := root_structure K G red F d
  exact ⟨hf.torus,fun _ hb q => (he.right red hd hf).zero red
    ((r.spaces hm).signed_square hb q.vector_weight)⟩

end
end PhaseTwo.Span
