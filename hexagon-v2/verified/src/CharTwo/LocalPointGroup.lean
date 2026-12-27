import CharTwo.SymbolSubgroupPoints
import CharTwo.FirstGroup

/-!
# The affine group cut out by a subgroup of rational points

The defining ideal is the ideal of all functions vanishing on the
subgroup. The quotient Hopf algebra represents its reduced closure.
This includes its points over nonreduced test rings and identifies
its tangent space inside that of the ambient group.
-/

namespace CharTwo.AffineGroup.Hull
noncomputable section
set_option autoImplicit false
open Algebra.TensorProduct
open scoped TensorProduct
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} (H : Subgroup (G.Point K)) [CommRing R] [Algebra K R]

abbrev ideal := vanishIdeal (H : Set (G.Point K))
abbrev Coord := A ⧸ ideal H
abbrev π : A →ₐ[K] Coord H := Ideal.Quotient.mkₐ K (ideal H)

theorem onto : Function.Surjective (π H) := Ideal.Quotient.mkₐ_surjective _ _

theorem zero_iff (a : A) : π H a = 0 ↔ ∀ x ∈ H, x.eval a = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

theorem comul (a : A) (ha : a ∈ ideal H) :
    Algebra.TensorProduct.map (π H) (π H) (G.Δ a) = 0 := by
  let x : G.Point (Coord H ⊗[K] Coord H) := ⟨includeLeft.comp (π H)⟩
  let y : G.Point (Coord H ⊗[K] Coord H) := ⟨includeRight.comp (π H)⟩
  have hx : InSubgroup H x := by
    intro a ha
    change (includeLeft : Coord H →ₐ[K] Coord H ⊗[K] Coord H) (π H a) = 0
    rw [(zero_iff H a).mpr ha,map_zero]
  have hy : InSubgroup H y := by
    intro a ha
    change (includeRight : Coord H →ₐ[K] Coord H ⊗[K] Coord H) (π H a) = 0
    rw [(zero_iff H a).mpr ha,map_zero]
  refine Eq.trans ?_ (hx.mul hy a ha)
  rw [Point.mul_eval]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | tmul a b =>
    rw [productMap_apply_tmul,Algebra.TensorProduct.map_tmul]
    change _ = (π H a ⊗ₜ[K] (1 : Coord H)) * ((1 : Coord H) ⊗ₜ[K] π H b)
    rw [tmul_mul_tmul,mul_one,one_mul]

def scheme : AffineGroup K (Coord H) :=
  G.quotientGroup (π H) (onto H)
    (Ideal.Quotient.liftₐ (ideal H) ((Algebra.TensorProduct.map (π H) (π H)).comp G.Δ) (comul H))
    (Ideal.Quotient.liftₐ (ideal H) G.ε (fun _ ha => (G.mem_m _).mp (vanishIdeal_le H ha)))
    (Ideal.Quotient.liftₐ (ideal H) ((π H).comp G.σ) fun a ha =>
      (zero_iff H _).mpr fun x hx => (show (x⁻¹).eval a = 0 from ha _ (H.inv_mem hx)))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

def incl : (scheme H).Hom G := Hom.ofComul (π H) fun _ => rfl

theorem pull : (incl H).pull = π H := rfl

theorem ε (a : A) : (scheme H).ε (π H a) = G.ε a := rfl

theorem point_inj : Function.Injective ((incl H).point (R := R)) := by
  intro x y h
  apply Point.ext
  apply AlgHom.ext
  intro a
  obtain ⟨a,rfl⟩ := onto H a
  exact congrArg (fun z : G.Point R => z.eval a) h

def lift {x : G.Point R} (hx : InSubgroup H x) : (scheme H).Point R :=
  ⟨Ideal.Quotient.liftₐ (ideal H) x.eval hx⟩

theorem incl_lift {x : G.Point R} (hx : InSubgroup H x) : (incl H).point (lift H hx) = x := rfl

theorem in_subgroup (x : (scheme H).Point R) : InSubgroup H ((incl H).point x) := by
  intro a ha
  rw [Hom.point_eval,pull,(zero_iff H a).mpr ha,map_zero]

theorem points (x : G.Point R) :
    x ∈ ((incl H).point (R := R)).range ↔ InSubgroup H x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact in_subgroup H y
  exact fun hx => ⟨lift H hx,incl_lift H hx⟩

def member {x : G.Point K} (hx : x ∈ H) : (scheme H).Point K :=
  lift H (fun _ ha => ha _ hx)

theorem incl_member {x : G.Point K} (hx : x ∈ H) : (incl H).point (member H hx) = x := rfl

theorem rational (hc : G.Closed (H : Set (G.Point K))) : ((incl H).point (R := K)).range = H := by
  ext x
  rw [points]
  exact ⟨fun hx => hc.test hx,fun hx _ ha => ha _ hx⟩

theorem separating : (scheme H).separating := by
  intro x y he
  obtain ⟨a,rfl⟩ := onto H x
  obtain ⟨b,rfl⟩ := onto H y
  rw [← sub_eq_zero,← map_sub,zero_iff]
  intro z hz
  rw [map_sub,sub_eq_zero]
  exact he (member H hz)

theorem tangent : (incl H).tangent.range = subgroupLie H := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩ a ha
    rw [Hom.tangent_apply,pull,(zero_iff H a).mpr ha,map_zero]
  intro v hv
  let u := ((ideal H).restrictScalars K).liftQ v.val.lin (fun _ ha => hv _ ha)
  let w := Dual.ofLin (scheme H) u
  have hw (a : A) : w.lin (π H a) = v.val.lin a := rfl
  have hw' : w ∈ (scheme H).lie := by
    intro a b
    obtain ⟨x,rfl⟩ := onto H a
    obtain ⟨y,rfl⟩ := onto H b
    rw [← map_mul,hw,hw,hw,ε,ε]
    exact v.property x y
  exact ⟨⟨w,hw'⟩,Subtype.ext (Dual.ext hw)⟩

theorem domain [Algebra.FiniteType K A] (hc : G.Connected (H : Set (G.Point K))) :
    IsDomain (Coord H) := by
  let := Algebra.FiniteType.isNoetherianRing K A
  let := hc.prime
  exact inferInstance

end
end CharTwo.AffineGroup.Hull
