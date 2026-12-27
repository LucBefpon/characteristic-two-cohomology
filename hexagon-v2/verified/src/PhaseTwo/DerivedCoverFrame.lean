import PhaseTwo.DerivedCoverGroup
import CharTwo.RankMinor

/-!
# Finite translation frames for the root coefficients
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

variable {X : Type} [Group X]

/-- A matrix coefficient expressed using finitely many of its translates. -/
structure Frame (c : X → K) where
  size : ℕ
  a : Fin size → X
  b : Fin size → X
  e : Fin size → Fin size → K
  expand : ∀ x y, c (x*y) =
    ∑ i, ∑ j, e i j * c (a j * y) * c (x * b i)

theorem frame_exists (c : X → K)
    (hf : Module.Finite K (Submodule.span K (Set.range fun y x => c (x*y)))) :
    Nonempty (Frame c) := by
  let W := Submodule.span K (Set.range fun y x => c (x*y))
  let r (y : X) : W := ⟨fun x => c (x*y),Submodule.subset_span ⟨y,rfl⟩⟩
  let u (x : X) : Module.Dual K W := (LinearMap.proj x).comp W.subtype
  have hr : Submodule.span K (Set.range r) = ⊤ := by
    apply Submodule.map_injective_of_injective W.injective_subtype
    rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype,← Set.range_comp]
    rfl
  let := hf
  obtain ⟨b,v,hv⟩ := Jacobson.basis_of_span r hr rfl
  obtain ⟨a,w,hw⟩ := Jacobson.basis_of_span u
    (Rank.span_evaluations u (fun z hz => Subtype.ext (funext hz)))
    (show Module.finrank K (Module.Dual K W) = Module.finrank K W from
      @Subspace.dual_finrank_eq K W _ _ _)
  refine ⟨⟨_,a,b,fun i j => w.repr (v.coord i) j,fun x y => ?_⟩⟩
  change u x (r y) = _
  conv_lhs => rw [← v.sum_repr (r y),map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,hv]
  change v.coord i (r y) * c (x * b i) = _
  conv_lhs => rw [← w.sum_repr (v.coord i),LinearMap.sum_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [hw]; rfl

namespace Lift

variable [IsDomain A] [IsIntegrallyClosed A] {P : Packet G I}

def coeff (i : I) (p : Lift P) : K := G.ε (p.u i)

omit [IsIntegrallyClosed A] [IsDomain A] in
theorem coeff_power (i : I) (p : Lift P) : coeff i p ^ P.n = p.g.eval (P.f i) := by
  have h : G.ε (G.rightPull p.g (P.f i)) = p.g.eval (P.f i) := by
    change G.regular (G.regularR p.g (P.f i)) 1 = _
    rw [G.regular_right,one_mul]
    rfl
  rw [coeff,← map_pow,← p.power,map_mul,map_pow,P.norm,h,one_pow,mul_one]

theorem first_linear (i : I) (p : Lift P) :
    ∃ L : A →ₗ[K] A, ∀ q : Lift P, L (q.u i) = (p*q).u i := by
  let m := LinearMap.mulLeft K (G.rightPull p.g (P.f i))
  have hi : Function.Injective m := fun _ _ e => mul_left_cancel₀ (Minor.right_ne p.g (P.nonzero i)) e
  obtain ⟨h,he⟩ := m.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨h.comp ((LinearMap.mulLeft K (p.u i)).comp (G.rightPull p.g).toLinearMap),fun q => ?_⟩
  change h (p.u i * G.rightPull p.g (q.u i)) = _
  rw [← mul_u]
  exact LinearMap.congr_fun he _

theorem frame (i : I) (π : X →* Lift P) : Nonempty (Frame (fun x => coeff i (π x))) := by
  choose L hL using fun x => first_linear i (π x)
  let m : A →ₗ[K] (X → K) := LinearMap.pi fun x => G.ε.toLinearMap.comp (L x)
  let := P.finite i
  let := Module.Finite.map (P.space i) m
  apply frame_exists
  refine Module.Finite.of_injective (Submodule.inclusion (p' := (P.space i).map m) ?_)
    (Submodule.inclusion_injective _)
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  refine ⟨(π y).u i,P.contains _ _ _ ((π y).power i),?_⟩
  funext x
  change G.ε (L x ((π y).u i)) = G.ε ((π (x*y)).u i)
  rw [map_mul,hL]

end Lift
end
end PhaseTwo.DerivedCover

