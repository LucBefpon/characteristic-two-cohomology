import PhaseTwo.ToralWeight

/-! # The open normalizer tangent along the torus -/

namespace PhaseTwo.Toral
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
open CharTwo.Extension.Rigidity PhaseTwo.Residual
variable {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} {hs : Function.Surjective π} {v : G.lie}


def commutatorSet (n : G.Point K) : Set (G.Point K) :=
  Set.range fun g => g*n*g⁻¹*n⁻¹

def movingTangent (n : G.Point K) : Submodule K G.lie :=
  Span.atIdentity (commutatorSet n)

theorem dense_commutators (red : G.Reductive) (ho : OpenAt F n) (f : A)
    (hf : ∀ b ∈ F.plus, (b*n*b⁻¹*n⁻¹).eval f = 0) :
    ∀ x ∈ commutatorSet n, x.eval f = 0 := by
  rintro _ ⟨g,rfl⟩
  change G.regular f (g*n*g⁻¹*n⁻¹) = 0
  rw [← G.regular_right]
  exact group_borel_dense red ho _ (fun b hb => by
    rw [← G.regular_apply,G.regular_right,G.regular_apply]; exact hf b hb) g

theorem fixed_minors (red : G.Reductive) (hn : F.Implements n w.toLinearMap) (hi : n⁻¹ = n)
    (ho : OpenAt F n) (ha : w a = a) {f g : A}
    (h₁ : d.Dominant (a+lam)) (h₂ : d.Dominant lam)
    (hf : F.Minor (a+lam) f) (hg : F.Minor lam g) :
    ∀ x ∈ commutatorSet n, x.eval (f-g) = 0 := by
  apply dense_commutators red ho
  intro b hb
  rw [(d.halves red).1] at hb
  obtain ⟨_,⟨t,rfl⟩,u,hu,rfl⟩ := F.T.half_mem.mp hb
  have hu' : u ∈ F.U := by rw [(d.radicals red).1]; exact hu
  rw [map_sub,commutator_minor red h₁ hf hn hi hu',commutator_minor red h₂ hg hn hi hu',
    map_add,ha,show (a+w lam)-(a+lam)=w lam-lam by abel,sub_self]

theorem toral_zero (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n⁻¹ = n) (ho : OpenAt F n)
    (ht : v ∈ subgroupLie F.T.τ.range) (hv : v ∈ movingTangent n) (ha : w a = a) :
    F.T.dChar a v = 0 := by
  obtain ⟨y,h₁,h₂⟩ := dominant_difference red d a
  have hf := principalMinor_spec red F d _ h₁
  have hg := principalMinor_spec red F d _ h₂
  have he := hv _ (fixed_minors red hn hi ho ha h₁ h₂ hf hg)
  have hh (b : F.P) (f : A) (hf : F.Minor b f) : v.val.lin f = -F.T.dChar b v := by
    rw [← F.T.dChar_neg ht]
    symm
    apply F.T.dChar_eq ht
    intro t
    rw [← one_mul (F.T.τ t),minor_torus hf,Point.one_eval,Algebra.algebraMap_self_apply,hf.norm,
      mul_one]
  rwa [map_sub,hh _ _ hf,hh _ _ hg,F.T.dChar_add ht,sub_eq_zero,neg_inj,add_eq_right] at he

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem anti_le (h : Anti F w n hs) :
    subgroupLie (subtorus F.T hs).τ.range ≤ movingTangent n := by
  intro y hy f hf
  apply hy
  intro z hz
  obtain ⟨t,ht,he⟩ := (subtorus F.T hs).pow_surjective (M := 2) (by decide) hz
  apply hf
  refine ⟨t,?_⟩
  have hc : n*t*n⁻¹ = t⁻¹ := by
    calc
      _ = n*(n⁻¹*t⁻¹*n)*n⁻¹ := by rw [h.inverse _ (Subgroup.inv_mem _ ht),inv_inv]
      _ = _ := by group
  calc
    _ = t*(n*t*n⁻¹)⁻¹ := by group
    _ = z := by rw [hc,inv_inv,← sq,he]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem anti_bound (h : Anti F w n hs)
    (ht : v ∈ subgroupLie F.T.τ.range)
    (hv : ∀ a, w a = a → F.T.dChar a v = 0) :
    v ∈ subgroupLie (subtorus F.T hs).τ.range := by
  let S := subtorus F.T hs
  choose j hj using fun z => hs z
  let χ := F.T.differentialAt v ht
  have h₁ (b c : F.P) (hbc : π b = π c) : χ b = χ c := by
    rw [← sub_eq_zero,← map_sub]
    exact hv _ ((h.kernel _).mp (by rw [map_sub,hbc,sub_self]))
  let f : CharTwo.Lattice s →+ K :=
    { toFun z := χ (j z)
      map_zero' := by rw [h₁ (j 0) 0 (by rw [hj,map_zero]),map_zero]
      map_add' x y := by rw [h₁ (j (x+y)) (j x+j y) (by rw [hj,map_add,hj,hj]),map_add] }
  obtain ⟨z,hz,hf⟩ := S.realizes_tangent f
  have hz' : z ∈ subgroupLie F.T.τ.range := by
    suffices S.τ.range ≤ F.T.τ.range from Hull.lie_le this hz
    rintro _ ⟨b,rfl⟩
    rw [show S = subtorus F.T hs from rfl,subtorus_at]
    exact ⟨_,rfl⟩
  have he : v = z := by
    apply sub_eq_zero.mp
    apply F.T.dChar_detect (Submodule.sub_mem _ ht hz')
    intro b
    have hc : S.dChar (π b) z = F.T.dChar b z := by
      apply S.dChar_eq hz (z := F.T.charLift b)
      intro y
      rw [show S = subtorus F.T hs from rfl,subtorus_at,F.T.charLift_eval,character_pull]
    rw [map_sub,← hc,hf,sub_eq_zero]
    exact h₁ b (j (π b)) (hj _).symm
  rwa [he]

theorem toral_tangent (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n⁻¹ = n) (ho : OpenAt F n)
    (h : Anti F w n hs) :
    movingTangent n ⊓ subgroupLie F.T.τ.range = subgroupLie (subtorus F.T hs).τ.range := by
  apply le_antisymm
  · intro v hv
    exact anti_bound h hv.2 fun _ => toral_zero red d hn hi ho hv.2 hv.1
  refine le_inf (anti_le h) (Hull.lie_le ?_)
  rintro _ ⟨u,rfl⟩
  rw [subtorus_at]
  exact ⟨_,rfl⟩

end
end PhaseTwo.Toral
