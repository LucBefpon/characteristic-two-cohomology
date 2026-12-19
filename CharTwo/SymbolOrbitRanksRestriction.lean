import CharTwo.SymbolOrbitRanksForms

/-! # Pullback on the orbit quotients under the central isogeny -/

noncomputable section
namespace CharTwo.PGL2
open AffineGroup
set_option autoImplicit false

variable {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {F : (S K).Flag} {J : (group K).Flag} (b : F.Data) (d : J.Data)

def orbitRestriction : d.Γ →ₗ[ℤ] b.Γ :=
  ((weightMap b d).comp d.Γ.subtype).codRestrict b.Γ
    (fun _ => by rw [SL2.self_dual]; exact Submodule.mem_top)

theorem orbitRestriction_apply (x : d.Γ) :
    (orbitRestriction b d x).val = weightMap b d x.val := rfl

theorem orbitRestriction_range : LinearMap.range (orbitRestriction b d) = b.orbitImage := by
  ext x
  rw [b.mem_orbitImage]
  have h : x.val ∈ LinearMap.range (weightMap b d) ↔
      ∃ a : F.P, a - b.w₀ a = x.val := by
    rw [weightMap_range]
    exact exists_congr fun a => by rw [SL2.longest,sub_neg_eq_add,eq_comm]
  rw [← h]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,rfl⟩
  · rintro ⟨y,hy⟩
    exact ⟨⟨y,by rw [self_dual]; exact Submodule.mem_top⟩,Subtype.ext hy⟩

def orbitPull : (d.Γ ⧸ d.orbitImage) →ₗ[ℤ] (b.Γ ⧸ b.orbitImage) :=
  d.orbitImage.mapQ b.orbitImage (orbitRestriction b d) (fun x _ =>
    show orbitRestriction b d x ∈ b.orbitImage from
      (orbitRestriction_range b d) ▸ LinearMap.mem_range_self _ _)

theorem orbitPull_zero : orbitPull b d = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk (orbitRestriction b d x) = (0 : b.Γ ⧸ b.orbitImage)
  rw [Submodule.Quotient.mk_eq_zero]
  exact (orbitRestriction_range b d) ▸ LinearMap.mem_range_self _ _

theorem Matched.orbitRestriction_test (h : Matched K F J) (x : d.Γ) :
    h.torusMap.pull (J.T.characterCoord x.val) =
      F.T.characterCoord (orbitRestriction b d x).val :=
  h.coordinate_pull b d x.val

end CharTwo.PGL2
