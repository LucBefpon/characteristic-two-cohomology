import MarkBridgeGerms
import SchemeMarkedProducts

/-!
# The induced comparisons on jets and on both realizations of completions

All vertical maps are obtained from the given marked ring maps. In particular
they do not depend on a choice of inverse for an étale chart.
-/
namespace MarkBridge
noncomputable section

open CharTwo.OrbitOpen PhaseTwo.Multiplicity PhaseTwo.OrbitFieldGradedLocal
open PhaseTwo.Manuscript.Local PhaseTwo.Manuscript.Local.Germ
open SchemeMarked
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    {p : A →ₐ[K] B} {q : S →ₐ[K] T}
    {u : A →ₐ[K] K} {x : B →ₐ[K] K} {w : S →ₐ[K] K} {y : T →ₐ[K] K}

/-- The natural map on completions of the local rings, in the algebra
of compatible jets. It agrees with the given map on fractions. -/
abbrev completedMap (hu : x.comp p = u) : Completed u →ₐ[K] Completed x :=
  Formal.pull (Formal.local_point hu)

theorem completedMap_germ (hu : x.comp p = u) (b : Stalk u) :
    completedMap hu (complete (Germ.eval u) b) =
      complete (Germ.eval x) (germMap p hu b) :=
  Formal.pull_complete (Formal.local_point hu) b

/-- A commuting square with horizontal isomorphisms has the universal
property used by the original Cartesian predicate (ordinary K-algebras). -/
theorem cartesian_equivs (E : A ≃ₐ[K] S) (D : B ≃ₐ[K] T)
    (h : ∀ a, D (p a) = q (E a)) : Cartesian E.toAlgHom p D.toAlgHom q := by
  refine ⟨AlgHom.ext h, ?_⟩
  intro W _ _ l r e
  let L := l.comp D.symm.toAlgHom
  have hl : L.comp D.toAlgHom = l := by
    apply AlgHom.ext
    intro b
    exact congrArg l (D.symm_apply_apply b)
  have hr : L.comp q = r := by
    apply AlgHom.ext
    intro s
    obtain ⟨a, rfl⟩ := E.surjective s
    change L (q (E a)) = r (E a)
    rw [← h]
    exact (DFunLike.congr_fun hl (p a)).trans (DFunLike.congr_fun e a)
  refine ⟨L, ⟨hl, hr⟩, ?_⟩
  rintro m ⟨hm, _⟩
  apply AlgHom.ext
  intro t
  obtain ⟨b, rfl⟩ := D.surjective t
  exact DFunLike.congr_fun (hm.trans hl.symm) b

variable {U : Arrow (Germ.eval u) (Germ.eval w)} {V : Arrow (Germ.eval x) (Germ.eval y)}

theorem jet_square (hu : x.comp p = u) (hw : y.comp q = w)
    (h : V.f.comp (germMap p hu) = (germMap q hw).comp U.f)
    (t : ℕ) (b : Jets (Germ.eval u) t) :
    Formal.jets V.point t (Formal.jets (Formal.local_point hu) t b) =
      Formal.jets (Formal.local_point hw) t (Formal.jets U.point t b) := by
  obtain ⟨a, rfl⟩ := jet_surj _ _ b
  rw [Formal.jets_apply, Formal.jets_apply, Formal.jets_apply, Formal.jets_apply]
  exact congrArg (jet (Germ.eval y) t) (DFunLike.congr_fun h a)

theorem completion_square (hu : x.comp p = u) (hw : y.comp q = w)
    (h : V.f.comp (germMap p hu) = (germMap q hw).comp U.f) (b : Completed u) :
    Formal.iso V (completedMap hu b) = completedMap hw (Formal.iso U b) :=
  Subtype.ext (funext fun t => jet_square hu hw h t (b.val t))

theorem completion_cartesian (hu : x.comp p = u) (hw : y.comp q = w)
    (h : V.f.comp (germMap p hu) = (germMap q hw).comp U.f) :
    Cartesian (Formal.iso U).toAlgHom (completedMap hu)
      (Formal.iso V).toAlgHom (completedMap hw) :=
  cartesian_equivs _ _ (completion_square hu hw h)

/-- Map on Mathlib's actual module completions. Its values at every
positive exponent are described below using the ring quotient coordinates. -/
def adicMap (hu : x.comp p = u) : AtCompletion u →ₗ[K] AtCompletion x :=
  (localAdic x).symm.toLinearMap.comp
    ((completedMap hu).toLinearMap.comp (localAdic u).toLinearMap)

theorem adicMap_apply (hu : x.comp p = u) (b : AtCompletion u) :
    localAdic x (adicMap hu b) = completedMap hu (localAdic u b) :=
  (localAdic x).apply_symm_apply _

theorem adicMap_of (hu : x.comp p = u) (b : Stalk u) :
    adicMap hu (AdicCompletion.of _ _ b) = AdicCompletion.of _ _ (germMap p hu b) := by
  apply (localAdic x).injective
  rw [adicMap_apply]
  exact completedMap_germ hu b

theorem adicMap_coordinate (hu : x.comp p = u) (b : AtCompletion u) (t : ℕ) (a : Stalk u)
    (ha : coordinate _ (t+1) b = Ideal.Quotient.mk _ a) :
    coordinate _ (t+1) (adicMap hu b) = Ideal.Quotient.mk _ (germMap p hu a) := by
  apply (stageJet (eval_ker x) t).injective
  change projectJet _ t (localAdic x (adicMap hu b)) = jet _ t (germMap p hu a)
  rw [adicMap_apply, completedMap, Formal.pull_project]
  change Formal.jets _ t (stageJet (eval_ker u) t (coordinate _ (t+1) b)) = _
  rw [ha, stageJet_mk, Formal.jets_apply]

theorem adicMap_mul (hu : x.comp p = u) (a b c : AtCompletion u)
    (h : ∀ t, coordinate _ t a * coordinate _ t b = coordinate _ t c) :
    ∀ t, coordinate _ t (adicMap hu a) * coordinate _ t (adicMap hu b) =
      coordinate _ t (adicMap hu c) := by
  rw [localAdic_mul u] at h
  rw [localAdic_mul x, adicMap_apply, adicMap_apply, adicMap_apply, ← map_mul, h]

theorem adic_square (hu : x.comp p = u) (hw : y.comp q = w)
    (h : V.f.comp (germMap p hu) = (germMap q hw).comp U.f) (b : AtCompletion u) :
    adicAlong V (adicMap hu b) = adicMap hw (adicAlong U b) := by
  apply (localAdic y).injective
  rw [adicAlong_apply, adicMap_apply, adicMap_apply, adicAlong_apply]
  exact completion_square hu hw h _

end
end MarkBridge

#print axioms MarkBridge.completedMap
#print axioms MarkBridge.completedMap_germ
#print axioms MarkBridge.cartesian_equivs
#print axioms MarkBridge.jet_square
#print axioms MarkBridge.completion_square
#print axioms MarkBridge.completion_cartesian
#print axioms MarkBridge.adicMap
#print axioms MarkBridge.adicMap_apply
#print axioms MarkBridge.adicMap_of
#print axioms MarkBridge.adicMap_coordinate
#print axioms MarkBridge.adicMap_mul
#print axioms MarkBridge.adic_square
