import PhaseTwo.RepDOpenMap
import CharTwo.VertexOrbitOpenFiber

/-!
# The scheme stabilizer and the orbit correspondence

A local fraction regular at the identity coset works on the entire
scheme stabilizer. Fppf descent gives a morphism of the represented
orbit opens commuting with their quotient projections.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.IntegrationDischarge
set_option autoImplicit false
set_option maxHeartbeats 640000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
open _root_.PhaseTwo.Chart CharTwo.OrbitOpen
open CharTwo.AffineGroup.AlgebraAction

variable {G : AffineGroup K A} {X : G.AlgebraAction B} {x : B →ₐ[K] K}
    {Y : G.AlgebraAction C} {y : C →ₐ[K] K}


theorem scheme_kernel_of_regular (h : orbit_regular X x Y y) :
    (Y.schemeStabilizer y).points R ≤ (X.schemeStabilizer x).points R := by
  intro v hv
  have he : v.eval.comp (Y.orbitAt y) = (1 : G.Point R).eval.comp (Y.orbitAt y) := by
    simpa only [one_mul] using right_coset Y y (1 : G.Point R) v hv
  have hf : v.eval.comp (X.orbitAt x) = (1 : G.Point R).eval.comp (X.orbitAt x) := by
    apply AlgHom.ext
    intro b
    obtain ⟨c,d,hd,hb⟩ := h 1 b
    have hz : IsUnit ((1 : G.Point R).eval (Y.orbitAt y d)) := by
      rw [Point.one_eval]
      exact (isUnit_iff_ne_zero.mpr (show G.ε (Y.orbitAt y d) ≠ 0 from hd)).map _
    apply hz.mul_left_inj.mp
    change v.eval (X.orbitAt x b) * _ = (1 : G.Point R).eval (X.orbitAt x b) * _
    have hc (u) : v.eval (Y.orbitAt y u) = (1 : G.Point R).eval (Y.orbitAt y u) :=
      DFunLike.congr_fun he u
    rw [← hc d,← map_mul,hb,hc,hc,← map_mul,hb]
  simpa only [inv_one,one_mul] using (relation X x 1 v).mp hf.symm

theorem open_correspondence {hx : Covers (X.orbitAt x) (charts (X.orbitAt x))}
    {hy : Covers (Y.orbitAt y) (charts (Y.orbitAt y))}
    (hX : Homogeneous (X.schemeStabilizer x) (projection X x hx))
    (hY : Homogeneous (Y.schemeStabilizer y) (projection Y y hy))
    (h : orbit_regular X x Y y) :
    ∃! p : Morphism (orbit Y y) (orbit X x),
      p.comp (projection Y y hy) = projection X x hx := by
  apply hY.quotient
  intro S _ _ g j hj
  exact hX.invariant g j (scheme_kernel_of_regular h hj)

def marked_at_ground (p : Morphism (orbit Y y) (orbit X x)) : Prop :=
  ∀ (g : G.Point K) (v : (orbit Y y).obj K),
    v.val = g.eval.comp (Y.orbitAt y) → (p.app v).val = g.eval.comp (X.orbitAt x)

def marked_at_tests (p : Morphism (orbit Y y) (orbit X x)) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S) (v : (orbit Y y).obj S),
    v.val = g.eval.comp (Y.orbitAt y) → (p.app v).val = g.eval.comp (X.orbitAt x)

theorem marked_of_projection {hx : Covers (X.orbitAt x) (charts (X.orbitAt x))}
    {hy : Covers (Y.orbitAt y) (charts (Y.orbitAt y))}
    {p : Morphism (orbit Y y) (orbit X x)}
    (he : p.comp (projection Y y hy) = projection X x hx) : marked_at_tests p := by
  intro S _ _ g v hv
  have hx' : v = (projection Y y hy).app g := Subtype.ext hv
  rw [hx']
  exact congrArg Subtype.val (compared he g)

theorem open_inverse {P Q : Target K} {m : Morphism (groupFunctor G) P}
    {n : Morphism (groupFunctor G) Q} {p : Morphism P Q} {q : Morphism Q P}
    (hm : Covered m) (hp : p.comp m = n) (hq : q.comp n = m) (u : P.obj R) :
    q.app (p.app u) = u := by
  obtain ⟨S,_,_,i,v,hi,he,_⟩ := hm u
  apply P.injective i hi
  rw [q.nat,p.nat,he,compared hp,compared hq]

end PhaseTwo.Rep
