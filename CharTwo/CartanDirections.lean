import CharTwo.PolarHomogeneous
import CharTwo.LocalRootVector
import CharTwo.SymbolCascadeGeometry

/-! # Root rays and a regular weight in the actual self-dual monoid -/
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

def linearHeight : F.P →ₗ[ℤ] ℤ where
  toFun := d.height
  map_add' := d.height_add
  map_smul' n x := smul_pair n x _

variable {d}

theorem NoDouble.ray (h : d.NoDouble) (hp : d.PositiveHeights) {a b : F.P}
    (ha : a ∈ d.roots) (hb : b ∈ d.roots) (hle : d.height a ≤ d.height b)
    (he : d.height a • b = d.height b • a) : a = b := by
  have h₁ := hp _ ha
  have h₂ := hp _ hb
  have hh := congrArg (fun x => Lattice.pair x (d.coroot b)) he
  rw [smul_pair,smul_pair,(d.reflection b hb).1] at hh
  have ht : 0 < Lattice.pair a (d.coroot b) :=
    (mul_pos_iff_of_pos_left h₂).mp (by rw [← hh]; omega)
  have hlt : Lattice.pair a (d.coroot b) ≤ 2 := by
    by_contra! hm
    have hgt := mul_lt_mul_of_pos_left hm h₂
    omega
  have hne : Lattice.pair a (d.coroot b) ≠ 1 := by
    intro ho
    rw [ho,mul_one] at hh
    have he' : b = a + a := by
      apply smul_right_injective F.P h₁.ne'
      dsimp only
      rw [he,← hh,mul_smul,show (2 : ℤ) = 1+1 from rfl,add_smul,one_smul]
    exact h _ ha (he' ▸ hb)
  rw [show Lattice.pair a (d.coroot b) = 2 by omega] at hh
  apply smul_right_injective F.P h₁.ne'
  have heq : d.height b = d.height a := by omega
  dsimp only
  rw [he,heq]

theorem NoDouble.directions (h : d.NoDouble) (hp : d.PositiveHeights) :
    Polar.Directions (fun i : d.roots => i.val) d.linearHeight where
  pos i := hp _ i.property
  distinct i j he := by
    rcases le_total (d.height i.val) (d.height j.val) with hle|hle
    · exact Subtype.ext (h.ray hp i.property j.property hle he)
    · exact Subtype.ext (h.ray hp j.property i.property hle he.symm).symm

theorem Opposes.sum_fixed (o : d.Opposes) :
    ∑ b ∈ d.roots, b = -d.w₀ (∑ b ∈ d.roots, b) := by
  have hi : Function.Injective (fun x => -d.w₀ x) := neg_injective.comp d.w₀.injective
  have hs : d.roots.image (fun x => -d.w₀ x) = d.roots := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact o y hy
    rw [Finset.card_image_of_injective _ hi]
  rw [map_sum,← Finset.sum_neg_distrib]
  conv_lhs => rw [← hs,Finset.sum_image hi.injOn]

variable [Infinite K]

def regularWeight (s : d.Signed) (o : d.Opposes) : d.Λ :=
  ⟨∑ b ∈ d.roots, b, (d.mem_Λ _).mpr ⟨o.sum_fixed,fun a ha => by
    rw [sum_pair]; exact (s.strictly_dominant ha).le⟩⟩

theorem regularWeight_pos (s : d.Signed) (o : d.Opposes) (i : d.roots) :
    0 < Lattice.pair (regularWeight s o).val (d.coroot i.val) := by
  change 0 < Lattice.pair (∑ b ∈ d.roots, b) _
  rw [sum_pair]
  exact s.strictly_dominant i.property

end
end CharTwo.AffineGroup.Flag.Data
