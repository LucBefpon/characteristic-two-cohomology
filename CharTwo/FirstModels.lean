import CharTwo.YonedaSymbols
import CharTwo.BarFrobenius

/-!
# What is computed by the cohomology algebra

Each assertion below concerns the actual Frobenius kernel, its rational
representations, or its self-extensions. In particular the comparison
with splicing has no hypothesis about reductivity or smoothness.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open Bar.Yoneda Bar.Yoneda.Extension Symbol Frontier.Tate

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B] {G : AffineGroup K A} {J : AffineGroup K B}
  {p q : ℕ}
attribute [local instance] finite_first finite_dist

open Bar.FiniteGroup Bar.Resolution
open scoped TensorProduct
variable (G)

theorem firstExt_independent : iSupIndep G.FirstExtq := by
  have h := iSupIndep.map_orderIso (Submodule.orderIsoMapComap G.barExt.toLinearEquiv)
    G.Hq_independent
  have e : (Submodule.orderIsoMapComap G.barExt.toLinearEquiv) ∘ G.Hq = G.FirstExtq :=
    funext G.barExt_degree
  rwa [e] at h

theorem firstExt_exhaustive : (⨆ n, G.FirstExtq n) = ⊤ := by
  have e : (fun n => (G.Hq n).map G.barExt.toLinearMap) = G.FirstExtq := funext G.barExt_degree
  rw [← e,← Submodule.map_iSup,G.Hq_exhaustive,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr G.barExt.surjective

/-- The specified complex is an augmented injective resolution of
the trivial rational representation of the indicated kernel scheme. -/
structure FirstResolution : Prop where
  fiber : ∀ {R : Type} [CommRing R] [Algebra K R] (g : G.Point R),
    G.relativeFrobenius.point g = 1 ↔ ∃! x : G.firstGroup.Point R, G.firstInclusion.point x = g
  finite : Module.Finite K G.First
  triviality : ∀ c, (trivial G.firstGroup).coact c = c ⊗ₜ[K] (1 : G.First)
  start_mono : Function.Injective (start G.aug)
  augmentation : (trivial G.firstGroup).Intertwines (resolutionTerm G.firstGroup 0)
    ((start G.aug).restrictScalars K)
  injectives : ∀ n, IsInjective G.firstGroup (resolutionTerm G.firstGroup n)
  differentials : ∀ n, (resolutionTerm G.firstGroup n).Intertwines
    (resolutionTerm G.firstGroup (n+1)) ((differential G.aug n).restrictScalars K)
  exact_start : LinearMap.range (start G.aug) = LinearMap.ker (differential G.aug 0)
  exact : ∀ n, LinearMap.range (differential G.aug n) = LinearMap.ker (differential G.aug (n+1))

theorem firstResolution : G.FirstResolution := by
  obtain ⟨ht,hm,ha,hi,hd,he,h⟩ := G.first_injective_resolution
  exact ⟨fun g => G.relativeFrobenius_fiber g,G.finite_first,ht,hm,ha,hi,hd,he,h⟩

/-- Direct-sum grading and comparison of the products on all three
cohomology models. The fourth description uses polynomials. -/
structure FirstModels : Prop where
  resolution : G.FirstResolution
  independent : iSupIndep G.FirstExtq
  exhaustive : (⨆ n, G.FirstExtq n) = ⊤
  homotopy : ∀ {q : ℕ} (F E : chainMaps G.aug), Raises G.aug F.val q → Raises G.aug E.val q →
    (homotopyClass G.aug F = homotopyClass G.aug E ↔
      ∃ S, HomotopyDegree G.aug S q ∧
        ∀ x, δ G.aug (S x) + S (δ G.aug x) = F.val x - E.val x)
  cup : ∀ q, (G.Hq q).map G.barExt.toLinearMap = G.FirstExtq q
  polynomial : ∀ q, (G.FirstExtq q).map G.extComparison.toLinearMap =
    G.polyD.piece (MvPolynomial.homogeneousSubmodule G.Index K q)
  diagonal : ∀ (z : Bar.cycles K G.Aug),
    G.extComparison (homotopyClass G.aug (liftCycles G.aug z)) =
      G.polyD.cls (Bar.diagonalCycles G.model.v G.polyD G.model.squareCompatible z)
  extension : ∀ {q} (x : Extension G.aug q) (z : Bar.Yoneda.Cycle G.aug), x.Checks z →
    G.yonedaDerived (Total.incl x.project) = homotopyClass G.aug (liftCycles G.aug z)
  comparison : ∀ {q} (x : G.YonedaDegree q),
    (G.extensionClass q x).val = G.yonedaDerived (Total.incl x)
  sequence : ∀ {q} (x y : Extension G.aug q),
    (G.extensionClass q x.project).val = (G.extensionClass q y.project).val ↔ x.Same y
  splice : ∀ {p q} (x : Self G.aug p) (y : Self G.aug q),
    (G.extensionClass _ (positive (x.splice y)).project).val =
      (G.extensionClass _ (positive x).project).val * (G.extensionClass _ (positive y).project).val
  baer : ∀ {p} (x y : Self G.aug p),
    (G.extensionClass _ (positive (x.baer y)).project).val =
      (G.extensionClass _ (positive x).project).val + (G.extensionClass _ (positive y).project).val

theorem firstModels : G.FirstModels :=
  ⟨G.firstResolution,G.firstExt_independent,G.firstExt_exhaustive,
    fun F E => homogeneous_class_iff G.aug F E,G.barExt_degree,G.extComparison_degree,
    G.extComparison_cls,fun x z => G.yoneda_derived_cycle x z,fun x => G.extensionClass_val x,
    fun x y => G.extensionClass_same x y,fun x y => G.extensionClass_splice x y,
    fun x y => G.extensionClass_baer x y⟩

end
end CharTwo.AffineGroup

#print axioms CharTwo.AffineGroup.firstModels
