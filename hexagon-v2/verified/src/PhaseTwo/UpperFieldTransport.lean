import CharTwo.SymbolPGLTransport
import CharTwo.LocalTorusHalf

/-! # Transport of torus charts between semilinearly related geometric groups -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ} {σ : K ≃+* K}

/-- A point isomorphism with a common scalar change on regular functions. -/
structure Transport (σ : K ≃+* K) (G : AffineGroup K A) (H : AffineGroup K B) where
  points : G.Point K ≃* H.Point K
  fromTarget : ∀ b, ∃ a, ∀ x, (points x).eval b = σ (x.eval a)
  toTarget : ∀ a, ∃ b, ∀ x, (points x).eval b = σ (x.eval a)

variable (p : Transport σ G H)

def Transport.symm : Transport σ.symm H G where
  points := p.points.symm
  fromTarget a := by
    obtain ⟨b,hb⟩ := p.toTarget a
    refine ⟨b,fun x => ?_⟩
    rw [← p.points.apply_symm_apply x,hb,RingEquiv.symm_apply_apply,MulEquiv.symm_apply_apply]
  toTarget b := by
    obtain ⟨a,ha⟩ := p.fromTarget b
    refine ⟨a,fun x => ?_⟩
    rw [← p.points.apply_symm_apply x,ha,RingEquiv.symm_apply_apply,MulEquiv.symm_apply_apply]

theorem Transport.closed {Z : Set (H.Point K)} (h : H.Closed Z) :
    G.Closed (p.points ⁻¹' Z) := by
  intro x hx
  obtain ⟨f,⟨n,b,c,hf⟩,hn,hz⟩ := h _ hx
  choose a ha using fun i => p.fromTarget (b i)
  refine ⟨fun y => σ.symm (f (p.points y)),⟨n,a,σ.symm ∘ c,?_⟩,?_,?_⟩
  · intro y
    apply σ.injective
    rw [RingEquiv.apply_symm_apply,hf,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,Function.comp_apply,RingEquiv.apply_symm_apply,ha]
  · exact (map_ne_zero_iff _ σ.symm.injective).mpr hn
  intro y hy
  exact (congrArg σ.symm (hz _ hy)).trans (map_zero σ.symm)

def Transport.homeo : PGL2.PointIso G H :=
  ⟨p.points,fun h => p.closed h,fun h => p.symm.closed h⟩

theorem Transport.mem_sub (M : Subgroup (G.Point K)) (x : G.Point K) :
    p.points x ∈ p.homeo.sub M ↔ x ∈ M := by
  change p.homeo.e x ∈ (p.homeo.sub M : Set _) ↔ _
  rw [p.homeo.pre,Set.mem_preimage,MulEquiv.symm_apply_apply]
  rfl

def units (σ : K ≃+* K) : Kˣ ≃* Kˣ where
  toFun := Units.map σ.toMonoidHom
  invFun := Units.map σ.symm.toMonoidHom
  left_inv u := Units.ext (σ.symm_apply_apply (u : K))
  right_inv u := Units.ext (σ.apply_symm_apply (u : K))
  map_mul' _ _ := map_mul _ _ _

def tuple (σ : K ≃+* K) : TorusPoints K r ≃* TorusPoints K r where
  toFun t i := units σ (t i)
  invFun t i := (units σ).symm (t i)
  left_inv _ := funext fun _ => (units σ).symm_apply_apply _
  right_inv _ := funext fun _ => (units σ).apply_symm_apply _
  map_mul' _ _ := funext fun _ => map_mul (units σ) _ _

theorem tuple_character (σ : K ≃+* K) (a : Lattice r) (t : TorusPoints K r) :
    character a (tuple σ t) = units σ (character a t) := by
  rw [character,character,map_prod]
  exact Finset.prod_congr rfl fun i _ => (map_zpow (units σ) (t i) (a i)).symm

theorem tuple_cocharacter (σ : K ≃+* K) (a : Lattice r) (t : Kˣ) :
    tuple σ (cocharacter a t) = cocharacter a (units σ t) :=
  funext fun i => map_zpow (units σ) t (a i)

end PhaseTwo.UpperField
