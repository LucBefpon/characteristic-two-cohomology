import TFBridgePointwise

/-!
# An explicit fppf lift on the signed line

Use the released quadratic algebra. No finite type or reducedness
assumption on the test ring is needed.
-/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.OrbitOpen
open _root_.PhaseTwo.ManuscriptLate.Spin (Double t incl t_sq)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R]
    {G : AffineGroup K A} {F : G.Flag} {n r : ℕ} {alt : Bool}

/-- The canonical square-root algebra is a free rank-two fppf extension. -/
theorem double_fppf [Nontrivial R] (q : R) : Fppf (incl q) := by
  let := Module.Free.of_basis (Spin.basis q)
  let := Function.Injective.nontrivial (Spin.injective q)
  exact ⟨faithfullyFlat_algebraMap.mpr (faithful_of_free (R := R) (S := Double q)),
    RingHom.finitePresentation_algebraMap.mpr inferInstance⟩

theorem square_root (K : Type) [Field K] [Algebra K R] (u : Rˣ) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra K S) (p : R →ₐ[K] S),
      Fppf p.toRingHom ∧ ∃ z : Sˣ, z^2 = Units.map p.toRingHom.toMonoidHom u := by
  rcases subsingleton_or_nontrivial R with _ | _
  · refine ⟨R,_,_,AlgHom.id K R,?_,1,Subsingleton.elim _ _⟩
    exact ⟨faithfullyFlat_algebraMap.mpr (show Faithful R R from
      ⟨flat_of_free,pure_of_split .id rfl⟩),RingHom.FinitePresentation.id R⟩
  let p := IsScalarTower.toAlgHom K R (Double u.val)
  have h : t u.val * (t u.val * incl u.val (u⁻¹).val) = 1 := by
    rw [← mul_assoc,← sq,t_sq,← map_mul,Units.mul_inv,map_one]
  let z : (Double u.val)ˣ := ⟨_,_,h,(mul_comm _ _).trans h⟩
  refine ⟨Double u.val,_,_,p,double_fppf u.val,z,Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val]
  exact t_sq u.val

variable [IsAlgClosed K] [Algebra K R]

/-- After an fppf extension the entire lifted line has literal preimages. -/
theorem line_lift (w : F.P ≃ₗ[ℤ] F.P) (y : F.Y)
    (neg : ∀ b, pair (w b) y = -pair b y) (u : Rˣ) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra K S) (p : R →ₐ[K] S),
      Fppf p.toRingHom ∧ Point.extend p ((along F y).hom R (fun _ => u)) ∈
        ((SpringerDifferenceTorus.difference w).hom S).range := by
  obtain ⟨S,_,_,p,hp,z,hz⟩ := square_root K u
  refine ⟨S,_,_,p,hp,fun i => z ^ y i,?_⟩
  have h : dualMap w.toLinearMap y = -y := by
    funext i
    change pair (w (unitVector i)) y = -y i
    rw [neg,Lattice.Diagonal.unit_pair]
  rw [difference_cochar,h,sub_neg_eq_add,(along F y).natural]
  change F.T.splitMap.hom S (fun i => z ^ (y+y) i) =
    F.T.splitMap.hom S (fun i => (Units.map p.toRingHom.toMonoidHom u) ^ y i)
  rw [← hz]
  apply congrArg (F.T.splitMap.hom S)
  funext i
  rw [Pi.add_apply,zpow_add,sq,mul_zpow]

variable [CharP K 2] {π : G.Hom (special K n alt)}

theorem kernel_lift (a : Axis π) (w : F.P ≃ₗ[ℤ] F.P) (y : F.Y)
    (neg : ∀ b, pair (w b) y = -pair b y)
    (mark : ∀ (S : Type) [CommRing S] [Algebra K S] (u : Sˣ) (hu : u.val^2 = 1),
      (along F y).hom S (fun _ => u) = a.point u.val hu)
    (x : G.Point R) (hx : π.point x = 1) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra K S) (p : R →ₐ[K] S),
      Fppf p.toRingHom ∧ Point.extend p x ∈ ((SpringerDifferenceTorus.difference w).hom S).range := by
  obtain ⟨s,hs,he⟩ := (a.kernel x).mp hx
  have h := (sq _).symm.trans hs
  let u : Rˣ := ⟨s,s,h,h⟩
  rw [← (mark R u hs).trans he]
  exact line_lift w y neg u

#print axioms double_fppf
#print axioms square_root
#print axioms line_lift
#print axioms kernel_lift
end PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
end
