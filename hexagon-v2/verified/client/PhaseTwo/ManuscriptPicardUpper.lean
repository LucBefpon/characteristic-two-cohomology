import PhaseTwo.ManuscriptPicardChartLines

/-!
# The projection of the split Springer presentation

Conjugacy into the unipotent radical on geometric points proves both
dominance and surjectivity on the whole prime spectrum. The reduced
coordinate ring is recognized by field-valued unipotence.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T S D : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    [CommRing S] [Algebra K S] [CommRing D] [Algebra K D]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {j : H.Hom G} {i : N.Hom G} {p : ℕ}

structure Upper (p : ℕ) (i : N.Hom G) : Prop where
  closed : i.ClosedImmersion
  space : Space N
  power : ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] (u : N.Point L), Power p u
  exhaust : ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    (x : G.Point L), Power p x → ∃ (g : G.Point L) (u : N.Point L), g*i.point u*g⁻¹ = x

variable (P : Product K A C S)

namespace Product

def image (i : N.Hom G) (l : S →ₐ[K] T) : G.Point T :=
  P.outer G l * i.point (P.inner N l) * (P.outer G l)⁻¹

theorem image_comp (i : N.Hom G) (l : S →ₐ[K] R) (g : R →ₐ[K] T) :
    P.image i (g.comp l) = Point.extend g (P.image i l) := by
  rw [image,image,map_mul,map_mul,map_inv]
  rfl

theorem image_pair (i : N.Hom G) (x : G.Point T) (u : N.Point T) :
    P.image i (P.pair x u) = x*i.point u*x⁻¹ := by
  rw [image,outer_pair,inner_pair]

theorem image_drop (i : N.Hom G) (l : S →ₐ[K] T) : P.image i (P.drop G N l) = 1 := by
  rw [drop,image_pair,map_one,mul_one,mul_inv_cancel]

end Product

namespace Upper

theorem on_image [IsReduced T] (d : Upper p i) (l : S →ₐ[K] T) :
    On p (P.image i l) := by
  apply (on_iff p _).mpr
  intro b hb
  apply IsNilpotent.eq_zero
  apply geometric_nilpotent (K := K)
  intro L _ _ _ g
  change (Point.extend g (P.image i l)).eval b = 0
  rw [← P.image_comp]
  exact hb L _ (((d.power L _).map i).conjugate _)

variable [IsDomain S] (d : Upper p i)

def project (d : Upper p i) : Coord p G →ₐ[K] S :=
  toPoint (d.on_image P (AlgHom.id K _))

theorem point_project (f : S →ₐ[K] T) :
    point (f.comp (d.project P)) = P.image i f := by
  rw [point_comp,project,point_toPoint,← P.image_comp]
  rfl

variable [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A]

theorem onto [IsAlgClosed L] (g : Coord p G →ₐ[K] L) :
    ∃ f : S →ₐ[K] L, f.comp (d.project P) = g := by
  obtain ⟨x,u,he⟩ := d.exhaust L _ (point_power g)
  exact ⟨P.pair x u,point_injective (by rw [point_project,P.image_pair,he])⟩

theorem covers : Covers (d.project P).toRingHom := by
  intro I hI
  let R := Coord p G ⧸ I
  let F := FractionRing R
  let L := AlgebraicClosure F
  let a := IsScalarTower.toAlgHom K R L
  have ha : Function.Injective a := by
    intro x y he
    apply IsFractionRing.injective R F
    apply (algebraMap F L).injective
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
    exact he
  let g := a.comp (Ideal.Quotient.mkₐ K I)
  obtain ⟨f,hf⟩ := d.onto P g
  refine ⟨RingHom.ker f.toRingHom,RingHom.ker_isPrime _,Ideal.ext fun b => ?_⟩
  change (f.comp (d.project P)) b = 0 ↔ _
  rw [hf]
  change a (Ideal.Quotient.mkₐ K I b) = 0 ↔ _
  rw [map_eq_zero_iff _ ha]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem injective : Function.Injective (d.project P) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  let := coord_reduced p G
  apply IsNilpotent.eq_zero
  apply geometric_nilpotent (K := K)
  intro L _ _ _ g
  obtain ⟨f,rfl⟩ := d.onto P g
  rw [AlgHom.comp_apply,hb,map_zero]

end Upper
end PhaseTwo.ManuscriptPicard.Unipotent
