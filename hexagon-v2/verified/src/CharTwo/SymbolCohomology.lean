import CharTwo.SymbolInversion
import CharTwo.PolynomialComparison
import CharTwo.VertexLocalization

/-!
# Symbols in the actual bar cohomology algebra

Smoothness identifies the inversion cochains with the polynomial model.
The resulting map on cohomology is followed by the inverse of the
multiplicative bar comparison. In particular `initialClass` takes values in
the cohomology ring of the first kernel, with its cup product.
-/

namespace CharTwo
open Symbol MvPolynomial Frontier.Tate
noncomputable section
set_option autoImplicit false

namespace Differential

variable {K Q R : Type} [Field K] [CommRing Q] [CommRing R]
  [Algebra K Q] [Algebra K R] (D : Differential K Q) (E : Differential K R)
  (f : Q →ₐ[K] R) (chain : ∀ x, E.d (f x) = f (D.d x))

theorem bijective_of_chain (bij : Function.Bijective f) :
    Function.Bijective (D.map E f chain) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨z, rfl⟩ := D.cls_surjective x
    rw [D.map_cls, E.cls_eq_zero_iff] at hx
    obtain ⟨y, hy⟩ := hx
    obtain ⟨u, rfl⟩ := bij.2 y
    refine D.cls_eq_zero_iff.mpr ⟨u, bij.1 ?_⟩
    exact (chain u).symm.trans hy
  · intro y
    obtain ⟨w, rfl⟩ := E.cls_surjective y
    obtain ⟨a, ha⟩ := bij.2 w.val
    have hz : D.d a = 0 := bij.1 (by rw [← chain, ha, E.d_cycle, map_zero])
    refine ⟨D.cls ⟨a, hz⟩, ?_⟩
    rw [D.map_cls]
    exact congrArg E.cls (Subtype.ext ha)

theorem map_piece_iff (bij : Function.Bijective f) {P : Submodule K Q} {S : Submodule K R}
    (graded : ∀ a, f a ∈ S ↔ a ∈ P) (x : D.H) :
    D.map E f chain x ∈ E.piece S ↔ x ∈ D.piece P := by
  constructor
  · intro h
    obtain ⟨w, hw, he⟩ := E.mem_piece.mp h
    obtain ⟨a, ha⟩ := bij.2 w.val
    have hz : D.d a = 0 := bij.1 (by rw [← chain, ha, E.d_cycle, map_zero])
    refine D.mem_piece.mpr ⟨⟨a, hz⟩, (graded a).mp (ha.symm ▸ hw), ?_⟩
    apply (D.bijective_of_chain E f chain bij).1
    rw [D.map_cls, ← he]
    exact congrArg E.cls (Subtype.ext ha)
  · intro h
    obtain ⟨z, hz, rfl⟩ := D.mem_piece.mp h
    exact E.mem_piece.mpr ⟨D.mapCycles E f chain z, (graded _).mpr hz,
      (D.map_cls E f chain _).symm⟩

end Differential

namespace AffineGroup

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] (G : AffineGroup K A) (smooth : G.Smooth)

/-- The actual map on cohomology induced by the identity-ideal comparison. -/
def adicCohomologyIso (smooth : G.Smooth) : G.adicD.H ≃ₐ[K] G.polyD.H :=
  AlgEquiv.ofBijective
    (G.adicD.map G.polyD (G.adicIso smooth).toAlgHom (G.adicIso_chain smooth))
    (G.adicD.bijective_of_chain _ _ _ (G.adicIso smooth).bijective)

theorem adicCohomology_grade (q : ℕ) (x : G.adicD.H) :
    G.adicCohomologyIso smooth x ∈ G.polyD.piece (homogeneousSubmodule G.Index K q) ↔
      x ∈ G.adicD.piece (grade K (adic G.m) q) :=
  G.adicD.map_piece_iff G.polyD (G.adicIso smooth).toAlgHom (G.adicIso_chain smooth)
    (G.adicIso smooth).bijective (fun _ => G.adicIso_graded smooth) x

/-- Cohomology of the transferred differential, canonically identified with
the full normalized bar cohomology algebra. -/
def adicCupIso (smooth : G.Smooth) : G.adicD.H ≃ₐ[K] G.H :=
  (G.adicCohomologyIso smooth).trans G.comparison.symm

theorem adicCupIso_grade (q : ℕ) (x : G.adicD.H) :
    G.adicCupIso smooth x ∈ G.Hq q ↔ x ∈ G.adicD.piece (grade K (adic G.m) q) := by
  change G.comparison.symm (G.adicCohomologyIso smooth x) ∈ _ ↔ _
  rw [← G.comparison_mem_iff, AlgEquiv.apply_symm_apply, G.adicCohomology_grade]

/-- Initial form of a fixed regular function is a polynomial cocycle. -/
def initialCycle (smooth : G.Smooth) {q : ℕ} (a : fixedRing G.σ.toRingHom)
    (ha : a.val ∈ G.m ^ q) : G.polyD.cycles :=
  ⟨G.initial smooth a.val ha, by
    rw [Differential.mem_cycles, G.inversion_d smooth ha]
    apply (G.initial_zero_iff smooth (G.inversion_raises ha)).mpr
    change a.val + G.σ.toRingHom a.val ∈ _
    rw [fixedRing_eq, twice K]
    exact (G.m ^ _).zero_mem⟩

/-- The cup-algebra class of this polynomial cocycle. -/
def initialClass (smooth : G.Smooth) {q : ℕ} (a : fixedRing G.σ.toRingHom)
    (ha : a.val ∈ G.m ^ q) : G.H :=
  G.comparison.symm (G.polyD.cls (G.initialCycle smooth a ha))

theorem initialClass_poly {q : ℕ} (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    G.comparison (G.initialClass smooth a ha) = G.polyD.cls (G.initialCycle smooth a ha) :=
  G.comparison.apply_symm_apply _

theorem initialClass_mem {q : ℕ} (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    G.initialClass smooth a ha ∈ G.Hq q := by
  rw [← G.comparison_mem_iff, G.initialClass_poly]
  exact G.polyD.mem_piece.mpr ⟨_, (mem_homogeneousSubmodule _ _).mpr
    (G.initial_homogeneous smooth ha), rfl⟩

theorem initialClass_mul {p q : ℕ} (a b : fixedRing G.σ.toRingHom)
    (ha : a.val ∈ G.m ^ p) (hb : b.val ∈ G.m ^ q) :
    G.initialClass smooth (a*b) (mul_pow_mem ha hb) =
      G.initialClass smooth a ha * G.initialClass smooth b hb := by
  apply G.comparison.injective
  rw [map_mul, G.initialClass_poly, G.initialClass_poly, G.initialClass_poly, ← map_mul]
  exact congrArg G.polyD.cls (Subtype.ext (G.initial_mul smooth ha hb))

/-- An intrinsic comparison with bar cohomology, with the prescribed map on
every representative. -/
structure SymbolIso (smooth : G.Smooth) where
  equiv : G.GrT ≃ₐ[K] G.H
  formula : ∀ q (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q),
    equiv (term G.F q (cls G.σ.toRingHom a) (cls_mem_F ha)) = G.initialClass smooth a ha

variable [CharP A 2]

theorem initialClass_adic {q : ℕ} (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    G.adicCupIso smooth (G.inversionTangent.symbol K a ha) = G.initialClass smooth a ha := rfl

theorem adicCohomology_norm (i : G.Index) :
    G.adicCohomologyIso smooth (G.inversionTangent.normClass K (G.coordLift_mem i)) =
      Vertex.squareClass G.polyD i := by
  apply congrArg G.polyD.cls
  apply Subtype.ext
  change G.adicIso smooth (G.inversionTangent.cycle K _ _).val = X i ^ 2
  rw [G.inversionTangent.norm_cycle_val K (G.coordLift_mem i), map_pow, ← G.coordLift_term, G.adicIso_fromPolynomial]

def SymbolIso.ofComparison (e : Symbol.Comparison K G.inversionTangent) :
    G.SymbolIso smooth where
  equiv := e.equiv.trans (G.adicCupIso smooth)
  formula n a ha := (congrArg (G.adicCupIso smooth) (e.formula n a ha)).trans
    (G.initialClass_adic smooth a ha)

end AffineGroup
end
end CharTwo
