import CharTwo.SymbolOrbitRanksGeometric
import CharTwo.SymbolPairLattices

/-! # The orbit quotient and its defect under change of positive pair and presentation -/

noncomputable section
namespace CharTwo.AffineGroup.Isomorphism.Alignment
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} {i : G.Isomorphism H}
    {F : G.Flag} {J : H.Flag} (c : i.Alignment F J)
    (b : F.Data) (d : J.Data) [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B]
    (red : H.Reductive)

theorem orbitImage (x : d.Γ) :
    c.gammaEquiv b d red x ∈ b.orbitImage ↔ x ∈ d.orbitImage := by
  rw [b.mem_orbitImage,d.mem_orbitImage,c.gammaEquiv_val]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨a,rfl⟩ := c.e.surjective a
    rw [c.longest b d red,← map_sub,c.e.injective.eq_iff] at ha
    exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨c.e a,by rw [c.longest b d red,← map_sub,ha]⟩

/-- An integral identification on the actual opposition quotients. -/
def orbitQuotient : (d.Γ ⧸ d.orbitImage) ≃ₗ[ℤ] (b.Γ ⧸ b.orbitImage) :=
  Submodule.Quotient.equiv _ _ (c.gammaEquiv b d red) (by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext x
    obtain ⟨x,rfl⟩ := (c.gammaEquiv b d red).surjective x
    rw [Submodule.mem_comap,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,c.orbitImage b d red])

theorem orbitQuotient_mk (x : d.Γ) :
    c.orbitQuotient b d red (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (c.gammaEquiv b d red x) := rfl

include c red in
theorem orbit_defect : b.f = d.f ∧ b.t₀ = d.t₀ := by
  have hd := d.orbit_involutive red
  have hb : b.InvolutiveLongest := by
    intro a
    obtain ⟨a,rfl⟩ := c.e.surjective a
    rw [c.longest b d red,c.longest b d red,hd a]
  have hf : b.f = d.f := by
    rw [hb.orbit_log_index,hd.orbit_log_index]
    exact congrArg (Nat.log 2) (Nat.card_congr (c.orbitQuotient b d red).toEquiv.symm)
  have he : b.f + b.t₀ = b.r := Nat.sub_add_cancel hb.opposition_rank_le
  have hj : d.f + d.t₀ = d.r := Nat.sub_add_cancel hd.opposition_rank_le
  rw [hf,c.r b d red,← hj] at he
  exact ⟨hf,Nat.add_left_cancel he⟩

end CharTwo.AffineGroup.Isomorphism.Alignment
