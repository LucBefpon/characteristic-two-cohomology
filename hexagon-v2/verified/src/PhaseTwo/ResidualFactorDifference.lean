import PhaseTwo.ResidualCocharPosition

/-!
# Regular coordinates of the difference morphism

On geometric points the difference lands in S by the central product
decomposition. Evaluating at the universal point and using the closed
immersion of S gives the same assertion over all test algebras.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A : Type} [Field K]
    [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}
 
open Module

variable {B R R' : Type} [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    [CommRing R'] [Algebra K R'] {N : AffineGroup K B} {U : N.Torus F.rank}
    {S : N.Torus s} {θ : N.Hom N} {hs : Function.Surjective π} {hρ : Function.Surjective ρ}

variable {H : Subgroup (N.Point K)}

def torusDifference (θ : N.Hom N) (y : N.Point R) : N.Point R := (θ.point y)⁻¹ * y

theorem torusDifference_natural (θ : N.Hom N) (p : R →ₐ[K] R') (y : N.Point R) :
    Point.extend p (torusDifference θ y) = torusDifference θ (Point.extend p y) := by
  rw [torusDifference,map_mul,map_inv,hom_extend]
  rfl

def evalUnits (y : N.Point R) (d : Fin s → Bˣ) : Fin s → Rˣ :=
  fun i => Units.map y.eval.toRingHom.toMonoidHom (d i)

theorem Factors.fixed_test (f : Factors H S θ) (m : (Hull.scheme H).Point R) :
    θ.point ((Hull.incl H).point m) = (Hull.incl H).point m := by
  apply Point.ext
  apply AlgHom.ext
  intro x
  change m.eval (Hull.π H (θ.pull x)) = m.eval (Hull.π H x)
  rw [f.restriction]

theorem Factors.difference_ground (f : Factors H S θ) (y : N.Point K) :
    torusDifference θ y ∈ S.τ.range := by
  obtain ⟨m,hm,t,ht,rfl⟩ := f.product y
  rw [torusDifference,map_mul,f.fixed m hm,f.inverse t ht,mul_inv_rev,inv_inv,
    mul_assoc,inv_mul_cancel_left]
  exact S.τ.range.mul_mem ht ht

variable [Infinite K]

def Difference (S : N.Torus s) (θ : N.Hom N) (d : Fin s → Bˣ) : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra K R] (y : N.Point R),
    S.splitMap.hom R (evalUnits y d) = torusDifference θ y

theorem Factors.difference (f : Factors H S θ) (sep : N.separating) :
    ∃ d : Fin s → Bˣ, Difference S θ d := by
  let y := (⟨AlgHom.id K B⟩ : N.Point B)
  have h : torusDifference θ y ∈ (S.splitMap.hom B).range := by
    rw [S.splitMap_range,Hull.points]
    intro b hb
    apply sep
    intro x
    have he : Point.extend x.eval y = x := rfl
    rw [map_zero]
    change (Point.extend x.eval (torusDifference θ y)).eval b = 0
    rw [torusDifference_natural,he]
    exact hb _ (f.difference_ground x)
  obtain ⟨d,hd⟩ := h
  refine ⟨d,?_⟩
  intro R _ _ x
  have he := S.splitMap.natural x.eval d
  rw [hd,torusDifference_natural] at he
  exact he.symm

theorem Difference.central {d : Fin s → Bˣ} (hd : Difference S θ d)
    (f : Factors H S θ) (sep : N.separating) (y : N.Point R) :
    torusDifference θ y ∈ Subgroup.center (N.Point R) := by
  rw [← hd y]
  exact torus_central sep f.central _

theorem Difference.mul {d : Fin s → Bˣ} (hd : Difference S θ d)
    (f : Factors H S θ) (sep : N.separating) (x y : N.Point R) :
    evalUnits (x*y) d = evalUnits x d * evalUnits y d := by
  apply S.splitMap_closed.1 R
  rw [map_mul,hd,hd,hd]
  have hc := Subgroup.mem_center_iff.mp (hd.central f sep x) (θ.point y)⁻¹
  rw [torusDifference,map_mul,mul_inv_rev,← mul_assoc,mul_assoc (θ.point y)⁻¹,
    show (θ.point x)⁻¹*x = torusDifference θ x from rfl,hc,mul_assoc]
  rfl

end
end PhaseTwo.Residual

