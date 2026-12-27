import PhaseTwo.ManuscriptCentralDifference
import PhaseTwo.ManuscriptCentralParameters

/-!
# A conjugation-stable cotangent splitting implies smooth centralizers

The coefficient test uses the universal point of the acting subgroup,
so the subgroup may be infinitesimal, disconnected, or both.
-/
namespace PhaseTwo.ManuscriptCentral
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Cartier
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 160000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}

open Algebra.TensorProduct
variable (π : H.Hom G)

theorem slice_motion (a : A) (u : B →ₗ[K] K) :
    slice u ((motion π G.generic).eval a) =
      G.conjugation.rep.action (Dual.ofLin G (u.comp π.pull.toLinearMap)) a := by
  let p : A →ₐ[K] B ⊗[K] A := includeRight
  have h : (motion π G.generic).eval = G.conjugation.point p (hpoint π A) :=
    (G.conjugation_point p (hpoint π A)).symm
  rw [h,point_def,Bar.FiniteGroup.Comodule.action_apply]
  change slice u (productMap p (hpoint π A).eval (G.conjugation.ρ a)) =
    Bar.FiniteGroup.slice _ (G.conjugation.ρ a)
  generalize G.conjugation.ρ a = t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | tmul a b =>
    rw [productMap_apply_tmul,Bar.FiniteGroup.slice_simple]
    change slice u (((1:B) ⊗ₜ[K] a) * (π.pull b ⊗ₜ[K] (1:A))) = u (π.pull b) • a
    rw [tmul_mul_tmul,one_mul,mul_one,slice_tmul]

theorem preservation (sep : G.separating) (P : Parameters G)
    {a : A} (ha : a ∈ P.V) (u : B →ₗ[K] K) : slice u (diff π a) ∈ P.V := by
  rw [diff,map_sub,slice_tmul,slice_motion]
  refine P.V.sub_mem ?_ (P.V.smul_mem _ ha)
  exact Representation.stable_of_points sep G.conjugation.rep P.V
    (fun g a h => (G.conjugation.act_rep g a).symm ▸ P.stable g a h) ha _

def linear (P : Parameters G) : Submodule K A := P.V ⊓ (ideal π).restrictScalars K

theorem enough (sep : G.separating) (P : Parameters G) :
    ideal π ≤ Ideal.span (linear π P : Set A) ⊔ G.m * ideal π := by
  apply Ideal.span_le.mpr
  rintro _ ⟨u,b,rfl⟩
  obtain ⟨⟨a,ha⟩,he⟩ := P.basis.surjective (G.jetCovector b)
  have h : G.centered b - a ∈ G.m ^ 1 := by
    rw [pow_one]
    exact G.m.sub_mem (G.centered_mem b) ((G.mem_m _).mpr (P.centered a ha))
  have hx := diff_sq π u ((G.jetCovector_ker h).mp (by
    rw [map_sub,G.jetCovector_centered,sub_eq_zero]
    exact he.symm))
  rw [diff_sub,diff_centered,map_sub] at hx
  have h₀ : slice u (diff π a) ∈ linear π P := ⟨preservation π sep P ha u,generator π u a⟩
  exact Submodule.mem_sup.mpr ⟨_,Ideal.subset_span h₀,_,hx,by abel⟩

theorem smooth_centralizer [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (s : G.Smooth) (P : Parameters G) : (equations π).scheme.Smooth := by
  intro R S _ _ _ _ p
  refine smooth_of_equations s (equations π) (linear π P) (fun _ h => h.2) ?_
    (enough π (G.separating_of_smooth s) P) p
  intro a b he
  exact Subtype.ext (congrArg (fun z : P.V => z.val) (P.basis.injective
    (show G.jetCovector.comp P.V.subtype ⟨a.val,a.property.1⟩ =
      G.jetCovector.comp P.V.subtype ⟨b.val,b.property.1⟩ from he)))

end
end PhaseTwo.ManuscriptCentral
