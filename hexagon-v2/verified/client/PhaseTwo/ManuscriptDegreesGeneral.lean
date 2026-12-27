import PhaseTwo.ManuscriptDegreesDeterminant

/-! # A nonempty principal open of linear Noether normalizations -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

namespace Generic
open CharTwo.Vertex CharTwo.Vertex.Regular CharTwo.Vertex.Free CharTwo.Vertex.Normalize
open CharTwo.Extension2C.PoincareAlgebra MvPolynomial

variable {K S : Type} [Field K] [CommRing S] [Algebra K S]
    {H : ℤ → S → Prop} (L : Grading (algebraMap K S) H)
    {ι σ : Type} [Fintype ι] [Fintype σ] {v : ι → S} {ℓ : σ → S}

theorem open_family [IsDomain S] [IsAlgClosed K]
    (h : StandardGraded K L) (hℓ : Normalized (L.part 1) ℓ)
    (e : Module.Basis ι K (σ → L.part 1)) :
    ∃ f : MvPolynomial ι K, aeval (e.repr fun i => ⟨ℓ i, hℓ.1 i⟩) f = 1 ∧
      ∀ v : σ → L.part 1, aeval (e.repr v) f ≠ (0 : K) →
        Normalized (L.part 1) (fun i => (v i).val) := by
  let := finite_residue_of_finite hℓ.2.2
  obtain ⟨n,hn⟩ := L.quotient_bound (r := ℓ) (p := 1) hℓ.1
  let V := L.part (n+1 : ℕ)
  let W := σ → L.part 1
  let : Module.Finite K V := piece_finite L h (n+1)
  let J := Fin (Module.finrank K V)
  let b := Module.finBasis K V
  have hh (j : J) : ∃ y : σ → L.part n, (b j).val = ∑ i, ℓ i * (y i).val := by
    have hz : (b j).val ∈ generated ℓ Finset.univ :=
      hn (show (n:ℤ) < (↑(n+1:ℕ):ℤ) from by omega) (b j).property
    obtain ⟨u,hu⟩ := generated_sum hz
    refine ⟨fun i => ⟨L.proj n (u i),L.homogeneous _ _⟩,?_⟩
    have he := congrArg (L.proj (n+1:ℕ)) hu
    rw [L.fixed (b j).property,map_sum] at he
    refine he.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [L.times (hℓ.1 i),Nat.cast_succ,add_sub_cancel_right]
  choose y hy using hh
  let m (j : J) : W →ₗ[K] V := {
    toFun v := ⟨∑ i, (v i).val * (y j i).val, by
      apply Submodule.sum_mem
      intro i _
      change _ ∈ L.part (n+1 : ℕ)
      rw [Nat.cast_succ,add_comm]
      exact L.multiply (v i).property (y j i).property⟩
    map_add' := fun v w => by
      apply Subtype.ext
      unfold W at *
      simp only [Pi.add_apply,Submodule.coe_add,add_mul,Finset.sum_add_distrib]
    map_smul' := fun c v => by
      apply Subtype.ext
      unfold W at *
      simp only [Pi.smul_apply,Submodule.coe_smul,smul_mul_assoc,Finset.smul_sum,RingHom.id_apply] }
  let x : W := fun i => ⟨ℓ i,hℓ.1 i⟩
  obtain ⟨f,hf,hu⟩ := basis_open e b m (x := x) (fun j => Subtype.ext (hy j).symm)
  refine ⟨f,hf,?_⟩
  intro v hv
  apply of_finite L hℓ _ (fun i => (v i).property)
  apply linear_system L h n
  intro z hz
  have hspan : (⟨z,hz⟩ : V) ∈ Submodule.span K (Set.range fun j => m j v) := by
    rw [hu v hv]
    trivial
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hspan
  refine ⟨fun i => ∑ j, c j • (y j i).val,fun i => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (y j i).property,?_⟩
  have hval : ∑ j, c j • (∑ i, (v i).val * (y j i).val) = z := by
    have hh := congrArg Subtype.val hc
    simp only [Submodule.coe_sum,Submodule.coe_smul] at hh
    exact hh
  rw [←hval]
  simp only [Finset.smul_sum,Finset.mul_sum,mul_smul_comm]
  exact Finset.sum_comm


end Generic

end
end PhaseTwo.ManuscriptDegrees
