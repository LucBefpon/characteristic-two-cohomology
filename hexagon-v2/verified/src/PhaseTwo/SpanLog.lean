import PhaseTwo.SpanTrace

/-! # The differential of a coefficient with vanishing root operators -/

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


structure LogWeight (d : F.Data) (a : F.P) (f : A) : Prop where
  torus : Eigen F a f
  root : ∀ b ∈ d.signedRoots, ∀ q : F.Parameter b, field G q.vector f = 0

variable {f k : A}

omit [Algebra.FiniteType K A] in
theorem LogWeight.mul (hf : LogWeight d a f) (hk : LogWeight d b k) :
    LogWeight d (a+b) (f*k) := by
  constructor
  · intro t
    change G.rightPull (F.T.τ t) (f*k) = _
    rw [map_mul,show G.rightPull _ f = _ from hf.torus t,
      show G.rightPull _ k = _ from hk.torus t,character_add,Units.val_mul,
      smul_mul_assoc,mul_smul_comm,smul_smul]
  intro i hi q
  rw [field_product,hf.root i hi q,hk.root i hi q,mul_zero,mul_zero,add_zero]

theorem LogWeight.square (red : G.Reductive) (hf : LogWeight d a f)
    (ha : ∀ v ∈ subgroupLie F.T.τ.range, F.T.dChar a v = 0) : ∃ r : A, f = r^2 := by
  let := red.domain
  have sep := G.separating_of_smooth red.smooth
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  suffices f ∈ squares K A by
    obtain ⟨z,hz⟩ := (mem_squares_iff (K := K) _).mp this
    exact ⟨z,hz.symm⟩
  apply smooth_square sep red.smooth
  intro v
  let l : G.lie →ₗ[K] A := (LinearMap.applyₗ (R := K) (M₂ := A) f).comp (field G)
  change v ∈ LinearMap.ker l
  apply d.weightProj_induction
  intro b
  rw [LinearMap.mem_ker]
  change field G (d.weightProj b v) f = 0
  have hw := d.weightProj_weight b v
  by_cases hb : b = 0
  · rw [hb] at hw ⊢
    have ht := rank.central _ hw
    rw [Eigen.tangent sep hf.torus ht,ha _ ht,zero_smul]
  by_cases hz : d.weightProj b v = 0
  · rw [hz,map_zero]; rfl
  have hs := rank.support b hb _ hz hw
  have he := hf.root _ ((d.mem_signedRoots _).mpr hs)
  rcases hs with h|h
  · obtain ⟨c,hc⟩ := (rank.spaces hd).plus _ h _ hw
    rw [hc,map_smul,LinearMap.smul_apply,he,smul_zero]
  obtain ⟨c,hc⟩ := (rank.spaces hd).minus _ h _ (by rw [neg_neg]; exact hw)
  have hm := hf.root (- -b) (by rw [neg_neg]; exact (d.mem_signedRoots _).mpr (.inr h))
  rw [hc,map_smul,LinearMap.smul_apply,hm,smul_zero]

omit [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K] in
theorem eigen_evaluate (h : Eigen F a f) (t : TorusPoints K F.rank) :
    (F.T.τ t).eval f = (character a t : K)*G.ε f := by
  have he := congrArg (fun u => (1 : G.Point K).eval u) (h t)
  change (1 : G.Point K).eval (G.regularR _ _) = (1 : G.Point K).eval _ at he
  rwa [← G.regular_apply,G.regular_right,one_mul,map_smul,Point.one_eval,
    Algebra.algebraMap_self_apply,smul_eq_mul] at he

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem square_torus (h : Eigen F (a+a) f) (he : G.ε f = 1) {r : A} (hr : f = r^2)
    {v : G.lie} (hv : v ∈ subgroupLie F.T.τ.range) : v.val.lin r = F.T.dChar a v := by
  symm
  apply F.T.dChar_eq hv
  intro t
  have hh := eigen_evaluate h t
  rw [he,mul_one,character_add,Units.val_mul,hr,map_pow,← pow_two] at hh
  exact frobenius_inj K 2 hh

end
end PhaseTwo.Span
