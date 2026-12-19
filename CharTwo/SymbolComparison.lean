import CharTwo.SymbolLower
import CharTwo.SymbolCount

/-!
# The graded symbol isomorphism from detection, height bounds and the vertex

A finite-dimensional count gives surjectivity of the lower map. Injectivity
of restriction at the vertex, combined with high-degree detection, then
allows finite correction starting in degree zero. This also proves
surjectivity of restriction, so a separate cokernel hypothesis is unnecessary.
-/

namespace CharTwo.Symbol
open Polynomial Vertex.Cover Frontier.Tate Module
set_option autoImplicit false
noncomputable section

variable {K A S : Type} [Field K] [CommRing A] [CommRing S]
  [Algebra K A] [Algebra K S] {W : ℕ → Ideal A} [Filtration W]

/-- Finite-dimensional upper bounds and the preservation of the indicated
layers by taking symbols. The filtration on the target need only exhaust. -/
structure Layers (K : Type) [Field K] {A S : Type} [CommRing A] [CommRing S]
    [Algebra K A] [Algebra K S] {W : ℕ → Ideal A} [Filtration W]
    (f : Gr W →ₐ[K] S) where
  source : ℕ → Submodule K A
  target : ℕ → Submodule K S
  finiteSource : ∀ i, FiniteDimensional K (source i)
  finiteTarget : ∀ i, FiniteDimensional K (target i)
  exhaust : ∀ y, ∃ i, y ∈ target i
  compatible : ∀ i n x, x ∈ source i → ∀ hx, f (term W n x hx) ∈ target i
  upper : ∀ i, finrank K (target i) ≤ finrank K (source i)

theorem Layers.surjective {f : Gr W →ₐ[K] S} (L : Layers K f)
    (sep : ∀ x, (∀ n, x ∈ W n) → x = 0) (inj : Function.Injective f) :
    Function.Surjective f := by
  intro y
  obtain ⟨i, hi⟩ := L.exhaust y
  let := L.finiteSource i
  let := L.finiteTarget i
  exact layer_surjective sep f.toLinearMap inj (L.source i) (L.target i)
    (L.compatible i) (L.upper i) hi

variable {V : ℕ → Ideal A} [Filtration V]

/-- Identity map on representatives for nested filtrations. -/
def changeFiltration (K : Type) [Field K] [Algebra K A] (le : W ≤ V) :
    Gr W →ₐ[K] Gr V where
  __ := mapGr (RingHom.id A) (fun n _ h => le n h)
  commutes' c := by
    change mapGr (RingHom.id A) (W := W) (V := V) (fun n _ h => le n h)
      (algebraMap K (Gr W) c) = algebraMap K (Gr V) c
    rw [gr_algebraMap, gr_algebraMap, mapGr_term]
    rfl

theorem changeFiltration_term (le : W ≤ V) {n : ℕ} {x : A} (hx : x ∈ W n) :
    changeFiltration K le (term W n x hx) = term V n x (le n hx) :=
  mapGr_term (RingHom.id A) (fun n _ h => le n h) hx

theorem changeFiltration_bijective (le : W ≤ V) (eq : W = V) :
    Function.Bijective (changeFiltration K le) := by
  subst V
  have he : (changeFiltration K le).toRingHom = RingHom.id _ := by
    apply ringHom_ext
    intro n a ha
    exact changeFiltration_term le ha
  have he' : ∀ x, changeFiltration K le x = x := fun x => DFunLike.congr_fun he x
  exact ⟨fun x y h => (he' x).symm.trans (h.trans (he' y)), fun y => ⟨y, he' y⟩⟩

theorem gr_range {R : Type} [CommRing R] (f : Gr W →+* S) (g : R →+* S)
    (terms : ∀ n x hx, ∃ y, g y = f (term W n x hx)) (x : Gr W) :
    ∃ y, g y = f x := by
  induction x using gr_induction W with
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a+b, by rw [map_add, ha, hb, map_add]⟩
  | hom n x hx => exact terms n x hx

variable [CharP A 2] {s : A →+* A} {m : Ideal A} [Fixes K s]

/-- Intrinsic comparison. Neither its type nor its formula involves a curve,
a choice of generators, a threshold, or a height filtration. -/
structure Comparison (K : Type) [Field K] {A : Type} [CommRing A] [CharP A 2]
    [Algebra K A] {s : A →+* A} [Fixes K s] {m : Ideal A} (h : Tangent s m) where
  equiv : Gr (F s m) ≃ₐ[K] (h.differential K).H
  formula : ∀ n (a : fixedRing s) (ha : a.val ∈ m ^ n),
    equiv (term (F s m) n (cls s a) (cls_mem_F ha)) = h.symbol K a ha

namespace Comparison
variable {h : Tangent s m} (e : Comparison K h)

/-- The symbol map commutes with the canonical degree projections. -/
theorem projects (q : ℕ) (x : Gr (F s m)) :
    h.classProj K q (e.equiv x) = e.equiv (proj (F s m) q x) := by
  induction x using gr_induction (F s m) with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | hom n x hx =>
    obtain ⟨a, ha, rfl⟩ := mem_F.mp hx
    rw [proj_term, e.formula n a ha, h.classProj_piece K q (h.symbol_mem K a ha)]
    split
    · exact (e.formula _ _ _).symm
    · exact (map_zero _).symm

theorem graded {q : ℕ} {x : Gr (F s m)} :
    e.equiv x ∈ h.piece K q ↔ x ∈ grade K (F s m) q := by
  constructor
  · intro hx
    have he := e.projects q x
    rw [h.classProj_piece K q hx, ite_eq_left rfl] at he
    exact (show x ∈ homogeneous (F s m) q from ⟨x, (e.equiv.injective he).symm⟩)
  · intro hx
    obtain ⟨u, hu, rfl⟩ := (mem_grade K _).mp hx
    obtain ⟨a, ha, rfl⟩ := mem_F.mp hu
    rw [e.formula q a ha]
    exact h.symbol_mem K a ha

/-- Any two constructions agree regardless of the auxiliary data. -/
theorem unique (e' : Comparison K h) : e.equiv = e'.equiv := by
  apply AlgEquiv.ext
  intro x
  induction x using gr_induction (F s m) with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | hom n x hx =>
    obtain ⟨a, ha, rfl⟩ := mem_F.mp hx
    rw [e.formula n a ha, e'.formula n a ha]

end Comparison

namespace Curve

variable {B ι : Type} [CommRing B] [Algebra K B] [DecidableEq ι]
  (c : Curve K s m B) (h : Tangent s m)
  {r : ℕ} (det : c.DetectFrom h r) (z : ι → A) (hz : ∀ i, z i ∈ m)

/-- After the vertex kernel vanishes every term in the image of the lower
map comes by restriction from an actual cohomology class. -/
theorem lower_range (inj : Function.Injective (res (c.charts h det z hz).d))
    (x : Gr c.V) : ∃ y, res (c.charts h det z hz).d y = (c.clearing h det z hz).lower x := by
  refine gr_range (c.clearing h det z hz).lower.toRingHom (res (c.charts h det z hz).d) ?_ x
  intro n t ht
  have eq := c.F_eq_V h (c.detect_of_vertex h det z hz inj)
  have ht' : t ∈ F s m n := by rw [eq]; exact ht
  obtain ⟨a, ha, rfl⟩ := mem_F.mp ht'
  exact ⟨_, (c.lower_symbol h det z hz a ha).symm⟩

theorem res_bijective (inj : Function.Injective (res (c.charts h det z hz).d))
    (onto : Function.Surjective (c.clearing h det z hz).lower) :
    Function.Bijective (res (c.charts h det z hz).d) := by
  refine ⟨inj, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := onto y
  exact c.lower_range h det z hz inj x

/-- Restriction as a ground-field algebra map. -/
def restriction : (h.differential K).H →ₐ[K] sections (c.charts h det z hz).d where
  __ := res (c.charts h det z hz).d
  commutes' a := (IsScalarTower.algebraMap_apply K (h.differential K).H
    (sections (c.charts h det z hz).d) a).symm

/-- The last step reducing the intrinsic symbol isomorphism to the lower map
and the vertex kernel. -/
def compareOfLower (inj : Function.Injective (res (c.charts h det z hz).d))
    (bij : Function.Bijective (c.clearing h det z hz).lower) : Comparison K h := by
  let i := AlgEquiv.ofBijective (changeFiltration K (W := F s m) (V := c.V) c.F_le_V)
    (changeFiltration_bijective _ (c.F_eq_V h (c.detect_of_vertex h det z hz inj)))
  let j := AlgEquiv.ofBijective (c.clearing h det z hz).lower bij
  let k := AlgEquiv.ofBijective (c.restriction h det z hz)
    (c.res_bijective h det z hz inj bij.2)
  refine ⟨(i.trans j).trans k.symm, ?_⟩
  intro n a ha
  apply k.injective
  change k (k.symm (j (i _))) = _
  rw [AlgEquiv.apply_symm_apply]
  change (c.clearing h det z hz).lower (changeFiltration K (W := F s m) (V := c.V)
      c.F_le_V (term (F s m) n (cls s a) (cls_mem_F ha))) =
    res (c.charts h det z hz).d (h.symbol K a ha)
  rw [changeFiltration_term]
  exact c.lower_symbol h det z hz a ha

/-- Height counting plus high-degree detection and the vertex kernel suffice
for the comparison. No high- or low-degree lifting hypothesis is used. -/
def compare [IsDomain B] (eInj : Function.Injective c.E)
    {i : ι} (hi : (c.family (z i)).coeff 1 ≠ 0)
    (L : Layers K (c.clearing h det z hz).lower)
    (inj : Function.Injective (res (c.charts h det z hz).d)) : Comparison K h :=
  let il := c.lower_injective h det z hz hi
  c.compareOfLower h det z hz inj ⟨il,
    L.surjective (fun _ hx => c.V_separated eInj hx) il⟩

end Curve
end
end CharTwo.Symbol
