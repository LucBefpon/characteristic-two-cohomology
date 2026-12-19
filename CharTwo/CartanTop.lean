import CharTwo.CartanEmbedding
import CharTwo.SymbolFlagComparison
import CharTwo.SymbolNormal

/-! # Normalized Cartan sections as elements of the coordinate ring -/
namespace CharTwo.AffineGroup.Flag.Data
open Symbol
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

theorem inducedSpace_mul {i j : F.P} {x y : A} (hx : x ∈ d.inducedSpace i)
    (hy : y ∈ d.inducedSpace j) : x*y ∈ d.inducedSpace (i+j) := by
  rw [d.mem_inducedSpace,map_mul]
  exact d.nabla_mul hx hy

theorem inducedSpace_one : (1 : A) ∈ d.inducedSpace 0 := by
  rw [d.mem_inducedSpace,map_one]
  exact d.nabla_one

namespace OrdinaryData
variable (p : d.OrdinaryData)

abbrev big : BigCell d.weights :=
  p.representative.bigCell (p.parameters.contracts p.positive) p.dense

include p in
theorem separates : G.separating := fun _ _ he => p.big.regular_injective (funext he)

def normalized (i : d.Λ) : NormalSection d.weights i.val :=
  (normal_section p.big (p.parameters.contracts p.positive) (p.sections i)).some

def topSection (i : d.Λ) : A :=
  d.asFunction p.separates (d.cartanFamily.incl i (p.normalized i).f)

theorem topSection_regular (i : d.Λ) :
    G.regular (p.topSection i) = (p.normalized i).f.val := d.asFunction_incl _ _ _

theorem topSection_mem (i : d.Λ) : p.topSection i ∈ d.inducedSpace i.val :=
  d.asFunction_mem _ _ _

theorem topSection_one (i : d.Λ) : G.regular (p.topSection i) 1 = 1 := by
  rw [p.topSection_regular,(p.normalized i).norm]

theorem topSection_ne (i : d.Λ) : p.topSection i ≠ 0 := by
  intro he
  have hn := p.topSection_one i
  rw [he,map_zero] at hn
  exact zero_ne_one hn

theorem topSection_high (i : d.Λ) : d.weights.Highest G.regularL i.val (p.topSection i) := by
  have h := (p.normalized i).highest p.big.oppositeCell p.big.normalizes
  constructor
  · intro t ht
    apply p.big.regular_injective
    funext g
    rw [G.regular_left,map_smul,p.topSection_regular]
    exact congrArg (fun f : d.nabla i.val => f.val g) ((d.weights.mem_eig _).mp h.1 t ht)
  · intro u hu
    apply p.big.regular_injective
    funext g
    rw [G.regular_left,p.topSection_regular]
    exact congrArg (fun f : d.nabla i.val => f.val g) (h.2 u hu)

theorem topSection_upper (i : d.Λ) {u : G.Point K} (hu : u ∈ F.U) (g : G.Point K) :
    G.regular (p.topSection i) (u⁻¹*g) = G.regular (p.topSection i) g := by
  rw [← G.regular_left,(p.topSection_high i).2 u hu]

theorem topSection_at_upper (i : d.Λ) {u : G.Point K} (hu : u ∈ F.U) :
    G.regular (p.topSection i) u = 1 := by
  have h := p.topSection_upper i (unipotents_inv hu) 1
  rwa [inv_inv,mul_one,p.topSection_one] at h

theorem topSection_unique (i : d.Λ) {x : A} (hx : x ∈ d.inducedSpace i.val)
    (he : ∀ u ∈ F.U, G.regular x u = 1) : x = p.topSection i := by
  apply sub_eq_zero.mp
  apply p.big.opposite_dense
  intro u hu t ht v hv
  have ht' := d.mem_inducedSpace.mp (p.topSection_mem i)
  have h := d.mem_inducedSpace.mp hx
  rw [map_sub,Pi.sub_apply,h.2.1 _ _ hv,ht'.2.1 _ _ hv,h.2.2 _ _ ht,ht'.2.2 _ _ ht,
    he u⁻¹ (unipotents_inv hu),p.topSection_at_upper i (unipotents_inv hu),sub_self]

theorem topSection_mul (i j : d.Λ) : p.topSection i * p.topSection j = p.topSection (i+j) := by
  apply p.topSection_unique (i+j) (inducedSpace_mul (d := d) (i := i.val) (j := j.val) (p.topSection_mem i) (p.topSection_mem j))
  intro u hu
  rw [map_mul,Pi.mul_apply,p.topSection_at_upper i hu,p.topSection_at_upper j hu,one_mul]

theorem topSection_zero : p.topSection 0 = 1 :=
  (p.topSection_unique 0 (inducedSpace_one (d := d)) (fun _ _ => by rw [map_one];rfl)).symm

end OrdinaryData
end
end CharTwo.AffineGroup.Flag.Data
