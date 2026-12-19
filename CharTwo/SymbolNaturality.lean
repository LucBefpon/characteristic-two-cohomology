import CharTwo.SymbolCohomology

/-!
# Functoriality of the intrinsic comparison

The pullback of an initial form along any homomorphism of smooth finite-type
affine groups is substitution by its differential. Naturality of the bar
comparison then gives the required statement for cup cohomology, including
conjugation equivariance. The proof makes no choices of curves or heights.
-/

namespace CharTwo
open Symbol MvPolynomial Frontier.Tate
noncomputable section
set_option autoImplicit false

namespace Symbol
variable {K A B : Type} [Field K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] {W : ℕ → Ideal A} {V : ℕ → Ideal B}
  [Filtration W] [Filtration V]

def mapGrAlg (f : A →ₐ[K] B) (hf : ∀ n x, x ∈ W n → f x ∈ V n) :
    Gr W →ₐ[K] Gr V where
  __ := mapGr f.toRingHom (W := W) (V := V) hf
  commutes' k := by
    change mapGr f.toRingHom (W := W) (V := V) hf (algebraMap K (Gr W) k) = _
    rw [gr_algebraMap, gr_algebraMap, mapGr_term]
    exact term_congr V (f.commutes k)

theorem mapGrAlg_term (f : A →ₐ[K] B) (hf : ∀ n x, x ∈ W n → f x ∈ V n)
    {n : ℕ} {x : A} (hx : x ∈ W n) :
    mapGrAlg f hf (term W n x hx) = term V n (f x) (hf n x hx) :=
  mapGr_term f.toRingHom (W := W) (V := V) hf hx

end Symbol

namespace AffineGroup
variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
  {G : AffineGroup K A} {H : AffineGroup K B} {L : AffineGroup K C}

namespace Hom
variable (f : G.Hom H)

/-- Pullback on the order filtration of the Tate algebra. -/
def pullGrT : H.GrT →ₐ[K] G.GrT :=
  mapGrAlg f.pullT fun _ _ h => f.pullT_mem h

theorem pullGrT_term {n : ℕ} {x : H.T} (hx : x ∈ H.F n) :
    f.pullGrT (term H.F n x hx) = term G.F n (f.pullT x) (f.pullT_mem hx) :=
  mapGrAlg_term f.pullT (W := H.F) (V := G.F) (fun _ _ h => f.pullT_mem h) hx

theorem pullGrT_graded {q : ℕ} {x : H.GrT} (hx : x ∈ grade K H.F q) :
    f.pullGrT x ∈ grade K G.F q := by
  obtain ⟨a, ha, rfl⟩ := (mem_grade K _).mp hx
  exact (mem_grade K _).mpr ⟨_, _, (f.pullGrT_term ha).symm⟩

@[simp] theorem pullGrT_id : (id G).pullGrT = AlgHom.id K G.GrT := by
  apply AlgHom.ext
  intro x
  induction x using gr_induction G.F with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | hom n x hx =>
    rw [pullGrT_term]
    exact term_congr _ (DFunLike.congr_fun pullT_id x)

theorem pullGrT_comp (g : H.Hom L) :
    (g.comp f).pullGrT = f.pullGrT.comp g.pullGrT := by
  apply AlgHom.ext
  intro x
  induction x using gr_induction L.F with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | hom n x hx =>
    rw [AlgHom.comp_apply, pullGrT_term, pullGrT_term, pullGrT_term]
    exact term_congr _ (DFunLike.congr_fun (pullT_comp g f) x)

theorem pull_mem_pow {n : ℕ} {a : B} (ha : a ∈ H.m ^ n) : f.pull a ∈ G.m ^ n :=
  map_pow_mem f.pull.toRingHom (fun _ h => f.m_le h) ha

/-- Pullback on the associated graded at the identity. -/
def pullAdic : H.Adic →ₐ[K] G.Adic :=
  mapGrAlg f.pull (fun _ _ h => f.pull_mem_pow h)

theorem pullAdic_term {n : ℕ} {x : B} (hx : x ∈ H.m ^ n) :
    f.pullAdic (term (adic H.m) n x hx) = term (adic G.m) n (f.pull x) (f.pull_mem_pow hx) :=
  mapGrAlg_term f.pull (W := adic H.m) (V := adic G.m) (fun _ _ h => f.pull_mem_pow h) hx

theorem pullAdic_linear (a : B) : f.pullAdic (H.linearSymbol a) = G.linearSymbol (f.pull a) := by
  rw [H.linearSymbol_apply, G.linearSymbol_apply, f.pullAdic_term]
  exact term_congr _ (by rw [centered_apply, centered_apply, map_sub, AlgHom.commutes, f.counit])

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem pullQ_coordinate (j : H.Index) :
    f.pullQ (X j) = G.linearJet (f.pull (H.coordLift j)) := by
  rw [f.pullQ_X, G.linearJet_apply, Restricted.linear]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matrix, ← H.coordLift_apply, f.tangent_apply]
  rfl

theorem fromPolynomial_natural :
    f.pullAdic.comp H.fromPolynomial = G.fromPolynomial.comp f.pullQ := by
  apply MvPolynomial.algHom_ext
  intro j
  rw [AlgHom.comp_apply, AlgHom.comp_apply, H.fromPolynomial_X, f.pullAdic_linear,
    f.pullQ_coordinate, G.fromPolynomial_linear]

theorem pullQ_initial (sG : G.Smooth) (sH : H.Smooth) {n : ℕ} {a : B} (ha : a ∈ H.m ^ n) :
    f.pullQ (H.initial sH a ha) = G.initial sG (f.pull a) (f.pull_mem_pow ha) := by
  apply (G.fromPolynomial_bijective sG).1
  have he := DFunLike.congr_fun f.fromPolynomial_natural (H.initial sH a ha)
  rw [AlgHom.comp_apply, AlgHom.comp_apply] at he
  rw [← he]
  unfold initial
  rw [H.fromPolynomial_adicIso, G.fromPolynomial_adicIso, f.pullAdic_term]

theorem pullH_initialClass (sG : G.Smooth) (sH : H.Smooth) {q : ℕ}
    (a : fixedRing H.σ.toRingHom) (ha : a.val ∈ H.m ^ q) :
    f.pullH (H.initialClass sH a ha) =
      G.initialClass sG (mapFixed f.pull.toRingHom f.inv a) (f.pull_mem_pow ha) := by
  apply G.comparison.injective
  rw [f.comparison_natural, H.initialClass_poly sH a ha,
    G.initialClass_poly sG (mapFixed f.pull.toRingHom f.inv a) (f.pull_mem_pow ha),
    Differential.map_cls]
  exact congrArg G.polyD.cls (Subtype.ext (f.pullQ_initial sG sH ha))

end Hom

def actGrT (g : G.Point K) : G.GrT →ₐ[K] G.GrT := (conjugate g).pullGrT

@[simp] theorem actGrT_one : actGrT (1 : G.Point K) = AlgHom.id K G.GrT := by
  rw [actGrT, conjugate_id, Hom.pullGrT_id]

theorem actGrT_mul (g h : G.Point K) : actGrT (g*h) = (actGrT g).comp (actGrT h) := by
  rw [actGrT, conjugate_comp, Hom.pullGrT_comp]
  rfl

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
  {sG : G.Smooth} {sH : H.Smooth}

namespace SymbolIso
variable (e : G.SymbolIso sG)

def toComparison [CharP A 2] : Symbol.Comparison K G.inversionTangent where
  equiv := e.equiv.trans (G.adicCupIso sG).symm
  formula n a ha := by
    apply (G.adicCupIso sG).injective
    exact ((G.adicCupIso sG).apply_symm_apply _).trans ((e.formula n a ha).trans
      (G.initialClass_adic sG a ha).symm)

theorem graded {q : ℕ} {x : G.GrT} : e.equiv x ∈ G.Hq q ↔ x ∈ grade K G.F q := by
  let := G.coordinate_char
  have he := G.adicCupIso_grade sG q (e.toComparison.equiv x)
  change G.adicCupIso sG ((G.adicCupIso sG).symm (e.equiv x)) ∈ G.Hq q ↔
    e.toComparison.equiv x ∈ G.inversionTangent.piece K q at he
  rw [AlgEquiv.apply_symm_apply] at he
  exact he.trans e.toComparison.graded

theorem natural (e' : H.SymbolIso sH) (f : G.Hom H) (x : H.GrT) :
    e.equiv (f.pullGrT x) = f.pullH (e'.equiv x) := by
  induction x using gr_induction H.F with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | hom n x hx =>
    obtain ⟨a, ha, rfl⟩ := mem_F.mp hx
    rw [f.pullGrT_term, e'.formula n a ha, f.pullH_initialClass sG sH]
    exact e.formula n (mapFixed f.pull.toRingHom f.inv a) (f.pull_mem_pow ha)

theorem equivariant (g : G.Point K) (x : G.GrT) :
    e.equiv (actGrT g x) = actH g (e.equiv x) := e.natural e (conjugate g) x

theorem unique (e' : G.SymbolIso sG) : e.equiv = e'.equiv := by
  apply AlgEquiv.ext
  intro x
  have he := e.natural e' (Hom.id G) x
  rw [Hom.pullGrT_id, Hom.pullH_id] at he
  exact he

end SymbolIso
end AffineGroup
end
end CharTwo
