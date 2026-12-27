import PhaseTwo.ManuscriptOrbitProduct

/-!
# A retraction of the Borel onto the fixed torus

Split the quotient of character lattices by lifting a basis. Composing
with the Borel projection gives a homomorphism of affine groups, whose
restriction to the fixed torus is the identity over every test algebra.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex CharTwo.Highest CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Levi
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {n : G.Point K}
    {w : F.P ≃ₗ[ℤ] F.P} {r s : ℕ}
    {π : CharTwo.Lattice r →ₗ[ℤ] CharTwo.Lattice s}
    {B T : Subgroup (G.Point K)}

theorem lattice_section (hπ : Function.Surjective π) :
    ∃ j : CharTwo.Lattice s →ₗ[ℤ] CharTwo.Lattice r, ∀ a, π (j a) = a := by
  choose x hx using fun i => hπ (unitVector i)
  refine ⟨Fintype.linearCombination ℤ x,fun a => ?_⟩
  rw [Fintype.linearCombination_apply,map_sum]
  simp only [map_smul,hx]
  exact sum_unit a

def Retracts (B T : Subgroup (G.Point K)) : Prop :=
  ∃ (ht : T ≤ B) (p : (Hull.scheme B).Hom (Hull.scheme T)),
    ∀ {R : Type} [CommRing R] [Algebra K R] (x : (Hull.scheme T).Point R),
      p.point ((Hull.along ht).point x) = x

omit [CharP K 2] in
theorem retracts_subtorus (U : G.Torus r) (hπ : Function.Surjective π)
    {η : CharTwo.Lattice r} (hb : B = U.half η) :
    Retracts B (subtorus U hπ).τ.range := by
  obtain ⟨j,hj⟩ := lattice_section hπ
  let V := subtorus U hπ
  let f := V.τ.rangeRestrict.comp ((pullPoints K j).comp (Torus.projection hb))
  have ht : V.τ.range ≤ B := by
    rw [hb]
    rintro _ ⟨t,rfl⟩
    exact U.torus_half _ ⟨pullPoints K π t,rfl⟩
  have hf (a : A) : ∃ z : A, ∀ x : B, x.val.eval z = (f x).val.eval a := by
    obtain ⟨S,c,hc⟩ := V.restrict_laurent j a
    refine ⟨U.diagonal_split.proj 0 (∑ i ∈ S, c i • U.charLift i),fun x => ?_⟩
    rw [Torus.projection_function hb x]
    change _ = ((V.τ.comp (pullPoints K j)) (Torus.projection hb x)).eval a
    rw [hc,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,U.charLift_eval,smul_eq_mul]
  obtain ⟨p,hp,_⟩ := Hull.regular_map f hf (by rw [hb]; exact U.half_closed _)
  have he : p.comp (Hull.along ht) = Hom.id _ := by
    apply Hull.hom_ext
    intro x
    obtain ⟨t,ht'⟩ := x.property
    let z : B := ⟨x.val,ht x.property⟩
    have h₁ : Torus.projection hb z = pullPoints K π t :=
      Torus.projection_apply hb z _ (U.rising η).one_mem (by rw [mul_one]; exact ht')
    have h₂ : pullPoints K j (pullPoints K π t) = t := by
      funext i
      change character (j (unitVector i)) (pullPoints K π t) = t i
      rw [character_pull,hj,character_unit]
    apply Hull.point_inj V.τ.range
    change (Hull.incl V.τ.range).point (p.point ((Hull.along ht).point
      (Hull.member V.τ.range x.property))) = x.val
    rw [Hull.along_member ht x,hp z]
    change V.τ (pullPoints K j (Torus.projection hb z)) = _
    rw [h₁,h₂]
    exact ht'
  exact ⟨ht,p,fun x => congrArg (fun g => Hom.point g x) he⟩

theorem retracts_fixed (red : G.Reductive) (d : F.Data) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) : Retracts F.plus (fixed_torus F n) := by
  obtain ⟨s,π,hπ,_,hτ⟩ := fixed_quotient hn (action_involutive hn ((invol_iff _).mp hi))
  rw [← hτ]
  exact retracts_subtorus F.T hπ (d.halves red).1

end PhaseTwo.ManuscriptOrbit
