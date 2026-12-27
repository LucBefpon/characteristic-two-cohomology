import PhaseTwo.GroundSectionLine
import PhaseTwo.GroundSectionRational

/-! # A simultaneous normalization over the ground field -/
namespace PhaseTwo.GroundSection
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}
    {L S : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    [CommRing S] [Algebra L S] {F : (G.extendField L).Flag} {d : F.Data}
    {e : R →+* S} {X : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction S}
variable (p : Model d X Y e)
variable {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
  (hs : UpperField.Matches F σ)
open UpperField

def Represents (i : d.Λ) (c : Additive Lˣ) : Prop :=
  ∃ x : R, Top d i (p.E (e x)) ∧ value p i 1 (e x) = c.toMul.val

theorem represents_zero : Represents p 0 0 := by
  refine ⟨1,by rw [map_one,map_one]; exact Top.one d,?_⟩
  classical
  rw [value_apply,map_one,map_one,Subalgebra.coe_one,AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single,Finsupp.single_eq_same,Pi.one_apply,one_pow]
  rfl

theorem represents_add {i j : d.Λ} {c b : Additive Lˣ}
    (hc : Represents p i c) (hb : Represents p j b) : Represents p (i+j) (c+b) := by
  classical
  obtain ⟨x,hx,hex⟩ := hc
  obtain ⟨y,hy,hey⟩ := hb
  refine ⟨x*y,by rw [map_mul,map_mul]; exact hx.mul hy,?_⟩
  rw [value_apply,map_mul,map_mul,hx.product hy,AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same,Pi.mul_apply,mul_pow]
  exact congrArg₂ (· * ·) hex hey

omit [CharP L 2] in
theorem scale_top {i : d.Λ} {x : S} (hx : Top d i (p.E x)) (c : L) :
    Top d i (p.E (c • x)) := by
  obtain ⟨a,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  rw [p.scalar]
  exact hx.smul a

theorem ratio {i : d.Λ} {x y : R} (hx : Top d i (p.E (e x))) (hy : Top d i (p.E (e y)))
    (hn : value p i 1 (e y) ≠ 0) :
    ∃ a : K, algebraMap K L a * value p i 1 (e y) = value p i 1 (e x) := by
  let c := value p i 1 (e x) / value p i 1 (e y)
  have he : e x = c • e y := by
    apply p.E.injective
    apply Top.unique p.data hx (scale_top p hy c)
    apply frobenius_inj L 2
    change value p i 1 (e x) = value p i 1 (c • e y)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn]
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  have hb := congrArg (p.geo.scalar.part u) he
  rw [p.geo.scalar.part_apply,hu,one_smul,p.geo.scalar.part_smul] at hb
  refine ⟨u c,?_⟩
  rw [hb,HeightField.ground_scale p.geo.scalar,map_smul,smul_eq_mul]

theorem represents_scale {i : d.Λ} {c b : Additive Lˣ} (hb : Represents p i b)
    (a : K) (ha : algebraMap K L a * b.toMul.val = c.toMul.val) : Represents p i c := by
  obtain ⟨x,hx,he⟩ := hb
  refine ⟨a • x,?_,?_⟩
  · rw [HeightField.ground_scale p.geo.scalar]
    exact scale_top p hx _
  rw [HeightField.ground_scale p.geo.scalar,map_smul,he,smul_eq_mul,ha]

variable [Algebra.FiniteType K A]

include hs in
theorem simultaneous :
    ∃ t : d.Λ →+ Additive Lˣ, ∀ i, Represents p i (t i) := by
  have hl (i : d.Λ) : ∃ c, Represents p i c := by
    obtain ⟨x,hx⟩ := value_ne p i
    obtain ⟨y,hy,hm,he⟩ := extract_top p hs x i
    exact ⟨Additive.ofMul (Units.mk0 _ hx),y,top p.data hy hm,he⟩
  refine MonoidForm.multiplicative_choice (Represents p) (represents_zero p)
    (represents_add p) hl ?_
  intro i j c b hc hb
  obtain ⟨w,hw⟩ := hl i
  obtain ⟨x,hx,hex⟩ := hc
  obtain ⟨y,hy,hey⟩ := represents_add p hw hb
  obtain ⟨a,ha⟩ := ratio p hx hy (hey.symm ▸ (w+b).toMul.ne_zero)
  rw [hex,hey] at ha
  change algebraMap K L a * (w.toMul.val * b.toMul.val) = c.toMul.val * b.toMul.val at ha
  rw [← mul_assoc] at ha
  exact represents_scale p hw a (mul_right_cancel₀ b.toMul.ne_zero ha)

end
end PhaseTwo.GroundSection
