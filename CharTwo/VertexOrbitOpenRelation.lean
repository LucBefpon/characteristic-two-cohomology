import CharTwo.VertexOrbitOpenCharts
import CharTwo.BarStabilizerDescent

/-!
# The orbit equivalence relation, retaining the full scheme stabilizer

The canonical map from G × C to the pair of points over the orbit
is naturally bijective on every test algebra, with no reducedness
required of the stabilizer or test algebra.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

open AffineGroup
variable {G : AffineGroup K A} (X : G.AlgebraAction B) (y : B →ₐ[K] K)

theorem right_coset (g j : G.Point S) (hj : j ∈ (X.schemeStabilizer y).points S) :
    (g * j).eval.comp (X.orbitAt y) = g.eval.comp (X.orbitAt y) := by
  rw [←SubgroupEquations.range,X.schemeStabilizer_test] at hj
  rw [X.orbitAt_comp,X.orbitAt_comp,mul_inv_rev,X.point_mul,hj]

theorem relation (g h : G.Point S) :
    g.eval.comp (X.orbitAt y) = h.eval.comp (X.orbitAt y) ↔
      g⁻¹*h ∈ (X.schemeStabilizer y).points S := by
  refine ⟨X.fiber_schemeStabilizer y g h,fun e => ?_⟩
  simpa only [mul_inv_cancel_left] using (right_coset X y g (g⁻¹*h) e).symm

abbrev Pair (S : Type) [CommRing S] [Algebra K S] :=
  {z : G.Point S × G.Point S //
    z.1.eval.comp (X.orbitAt y) = z.2.eval.comp (X.orbitAt y)}

def pairMap (f : S →ₐ[K] T) (p : Pair X y S) : Pair X y T :=
  ⟨(Point.extend f p.val.1,Point.extend f p.val.2),
    congrArg (fun a : B →ₐ[K] S => f.comp a) p.property⟩

def orbitPair (w : G.Point S × (X.schemeStabilizer y).scheme.Point S) : Pair X y S := by
  refine ⟨(w.1,w.1 * (X.schemeStabilizer y).incl.point w.2),?_⟩
  exact (right_coset X y w.1 _ (by rw [← SubgroupEquations.range]; exact ⟨w.2,rfl⟩)).symm

theorem orbitPair_bijective :
    Function.Bijective (orbitPair X y (S := S)) := by
  constructor
  · rintro ⟨g,u⟩ ⟨h,v⟩ e
    have e₁ : g = h := congrArg (fun p => p.val.1) e
    subst h
    have e₂ : g * (X.schemeStabilizer y).incl.point u = g * (X.schemeStabilizer y).incl.point v :=
      congrArg (fun p => p.val.2) e
    exact Prod.ext rfl ((X.schemeStabilizer y).immersion.injective (mul_left_cancel e₂))
  rintro ⟨⟨g,h⟩,e⟩
  have hj := (relation X y g h).mp e
  rw [← SubgroupEquations.range] at hj
  obtain ⟨j,hj⟩ := hj
  exact ⟨(g,j),Subtype.ext (Prod.ext rfl (show g * (X.schemeStabilizer y).incl.point j = h by
    rw [hj,mul_inv_cancel_left]))⟩

def pairEquiv (S : Type) [CommRing S] [Algebra K S] :
    G.Point S × (X.schemeStabilizer y).scheme.Point S ≃ Pair X y S :=
  Equiv.ofBijective _ (orbitPair_bijective X y)

theorem pairEquiv_natural (f : S →ₐ[K] T)
    (w : G.Point S × (X.schemeStabilizer y).scheme.Point S) :
    pairMap X y f (pairEquiv X y S w) =
      pairEquiv X y T (Point.extend f w.1,Point.extend f w.2) := by
  exact Subtype.ext (Prod.ext rfl (map_mul (Point.extend f) w.1
    ((X.schemeStabilizer y).incl.point w.2)))

end
end CharTwo.OrbitOpen
