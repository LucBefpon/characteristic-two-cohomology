import Extension2C.PoincareOrbits
import ExtensionA204.FaceAndDoubleRees

/-!
# The actual restricted cone quotient and its first-kernel invariants

For an equivariant quotient of the cone we construct the action on
`k[Z]^{G₁}`, its inverse twist, and the restriction out of the cup ring.
For a conical quotient the standard grading descends. The restriction
has the expected homogeneous degrees before any filtration comparison.
-/

noncomputable section

namespace CharTwo.AstraSprint.Orbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Vertex CharTwo.Vertex.Regular CharTwo.Vertex.Free
open CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.FaceAndDoubleRees
open CharTwo.Extension2C.PoincareAlgebra CharTwo.Extension2C.PoincareOrbits
open MvPolynomial
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1200000

section Grading

variable {K C S R : Type} [Field K] [CommRing C] [Algebra K C]
  [CommRing S] [Algebra K S] [CommRing R] [Algebra K R]
  {HC : ℤ → C → Prop} {HS : ℤ → S → Prop}

/-- The homogeneous subspaces of a quotient given by the map `π`. -/
def imagePart (HC : ℤ → C → Prop) (π : C →ₐ[K] S) (q : ℤ) (s : S) : Prop :=
  ∃ x, HC q x ∧ π x = s

variable (L : Grading (algebraMap K C) HC) (π : C →ₐ[K] S)
  (hπ : Function.Surjective π) (hk : ∀ q c, π c = 0 → π (L.proj q c) = 0)

include hk in
theorem trunc_eq (q : ℤ) {c c' : C} (h : π c = π c') :
    π (L.proj q c) = π (L.proj q c') := by
  have ht := hk q (c - c') (by rw [map_sub, h, sub_self])
  rwa [map_sub, map_sub, sub_eq_zero] at ht

include hπ hk in
theorem project_image (q : ℤ) :
    ∃ p : S →+ S, ∀ c, p (π c) = π (L.proj q c) := by
  let p := fun s => π (L.proj q (hπ s).choose)
  have hp (c : C) : p (π c) = π (L.proj q c) :=
    trunc_eq L π hk q (hπ (π c)).choose_spec
  have hz : p 0 = 0 := by rw [← map_zero π, hp, map_zero, map_zero]
  have ha (s t : S) : p (s + t) = p s + p t := by
    obtain ⟨a, rfl⟩ := hπ s
    obtain ⟨b, rfl⟩ := hπ t
    rw [← map_add, hp, hp, hp, map_add, map_add]
  exact ⟨⟨⟨p, hz⟩, ha⟩, hp⟩

def imageGrading (hπ : Function.Surjective π)
    (hk : ∀ q c, π c = 0 → π (L.proj q c) = 0) :
    Grading (algebraMap K S) (imagePart HC π) where
  proj q := (project_image L π hπ hk q).choose
  homogeneous q s := by
    obtain ⟨c, rfl⟩ := hπ s
    exact ⟨_, L.homogeneous q c, ((project_image L π hπ hk q).choose_spec c).symm⟩
  on_pure := by
    rintro q _ ⟨c, hc, rfl⟩ p
    rw [(project_image L π hπ hk p).choose_spec, L.on_pure hc]
    split <;> simp
  decompose s := by
    obtain ⟨c, rfl⟩ := hπ s
    obtain ⟨T, hT⟩ := L.decompose c
    refine ⟨T, ?_⟩
    exact (Finset.sum_congr rfl (fun p _ => (project_image L π hπ hk p).choose_spec c)).trans
      (by rw [← map_sum, hT])
  multiply := by
    rintro p q _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, L.multiply hx hy, map_mul _ _ _⟩
  scalar c := ⟨_, L.scalar c, π.commutes c⟩
  positive := by
    rintro q _ hq ⟨x, hx, rfl⟩
    rw [L.positive hq hx, map_zero]

theorem image_standard (h : StandardGraded K L) (hπ : Function.Surjective π)
    (hk : ∀ q c, π c = 0 → π (L.proj q c) = 0) :
    StandardGraded K (imageGrading L π hπ hk) where
  connected := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, rfl⟩ := h.connected _ hx
    exact ⟨k, (π.commutes k).symm⟩
  gen_deg_one := by
    obtain ⟨ι, hι, v, hv, hs⟩ := h.gen_deg_one
    refine ⟨ι, hι, π ∘ v, fun i => ⟨_, hv i, rfl⟩, ?_⟩
    have he : aeval (R := K) (π ∘ v) = π.comp (aeval v) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    rw [he]
    exact hπ.comp hs

/-- A map taking homogeneous elements into homogeneous elements intertwines projections. -/
theorem proj_map (M : Grading (algebraMap K S) HS)
    (h : ∀ q x, HC q x → HS q (π x)) (q : ℤ) (x : C) :
    M.proj q (π x) = π (L.proj q x) := by
  obtain ⟨T, hT⟩ := L.decompose x
  rw [← hT, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [M.on_pure (h p _ (L.homogeneous p x)), L.on_pure (L.homogeneous p x)]
  split <;> simp

/-- Transfer the grading to a subring when a surjective graded map onto it is available. -/
def subGrading (M : Grading (algebraMap K S) HS)
    (f : C →ₐ[K] R) (i : R →ₐ[K] S)
    (hs : Function.Surjective f) (hi : Function.Injective i)
    (h : ∀ q x, HC q x → HS q (i (f x))) :
    Grading (algebraMap K R) (fun q x => HS q (i x)) := by
  have he (q : ℤ) (x : C) : M.proj q (i (f x)) = i (f (L.proj q x)) :=
    proj_map L (i.comp f) M h q x
  have hk (q : ℤ) (c : C) (hc : f c = 0) : f (L.proj q c) = 0 := by
    apply hi
    rw [← he, hc, map_zero, map_zero]
  have hp : imagePart HC f = (fun q x => HS q (i x)) := by
    funext q x
    apply propext
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact h q y hy
    · intro hx
      obtain ⟨c, rfl⟩ := hs x
      exact ⟨_, L.homogeneous q c, hi ((he _ _).symm.trans (M.fixed hx))⟩
  exact hp ▸ imageGrading L f hs hk

def mapU [CharP K 2] (f : C →ₐ[K] S) : Untwist K C →ₐ[K] Untwist K S where
  __ := (Untwist.of K S).toRingHom.comp
    (f.toRingHom.comp (Untwist.of K C).symm.toRingHom)
  commutes' c := congrArg (Untwist.of K S) (f.commutes (c ^ 2))

end Grading

section Invariants

variable {K A S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [CommRing S] [Algebra K S] {G : AffineGroup K A}
  (Y : G.AlgebraAction S)

/-- Stability on ground-field points follows from normality on all test algebras. -/
theorem first_stable (g : G.Point K) (x : S) (hx : x ∈ Y.firstInvariants) :
    Y.act g x ∈ Y.firstInvariants := by
  intro R _ _ p h hh
  have he (t : S →ₐ[K] R) : t (Y.act g x) = Y.point t (base R g) x := by
    change (t.comp (Y.point (AlgHom.id K S) (base S g))) x = _
    rw [Y.point_extend, extend_base]
    rfl
  rw [he, he, ← Y.point_mul]
  have hh' := (conjugate g).inFirst hh
  have eq : h * base R g = base R g * (conjugate g).point h := by
    rw [conjugate_point, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [eq, Y.point_mul]
  exact hx _ _ _ hh'

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem first_action_exists (s : G.Smooth) :
    ∃ W : G.AlgebraAction Y.firstInvariants, W.Equivariant Y Y.firstInvariants.val := by
  have ht : Symbol.Weights.Stable Y.rep.onPoints Y.firstInvariants.toSubmodule := by
    intro g x hx
    rw [Y.act_rep]
    exact first_stable Y g x hx
  apply AlgebraAction.exists_of_injective Y _ Subtype.val_injective
  intro u a
  exact ⟨⟨_, Representation.stable_of_points (G.separating_of_smooth s) _ _ ht a.property u⟩, rfl⟩

def firstAction (s : G.Smooth) : G.AlgebraAction Y.firstInvariants :=
  (first_action_exists Y s).choose

theorem first_equivariant (s : G.Smooth) :
    (firstAction Y s).Equivariant Y Y.firstInvariants.val :=
  (first_action_exists Y s).choose_spec

theorem first_factors (s : G.Smooth) :
    Representation.FactorsFrobenius (firstAction Y s).rep := by
  apply (Representation.factors_iff_lie _ s).mpr
  intro x v
  apply Subtype.ext
  change Y.firstInvariants.val ((firstAction Y s).rep.action v.val x) = 0
  rw [← AlgebraAction.Equivariant.on_rep (first_equivariant Y s)]
  exact (Y.first_deriv x.val).mp x.property v

def firstUntwist (s : G.Smooth) : G.AlgebraAction (Untwist K Y.firstInvariants) :=
  (firstAction Y s).untwist s (first_factors Y s)

variable {Y} {π : G.Cone →ₐ[K] S} {s : G.Smooth}
  (he : (G.coneAction s).Equivariant Y π)

/-- Evaluation of actual cup classes on the invariant locus. -/
def restrictCup (he : (G.coneAction s).Equivariant Y π) : G.H →ₐ[K] Y.firstInvariants :=
  (π.comp G.evalH).codRestrict _ (fun x => he.on_first (G.evalH_invariant s x))

/-- The same restriction after inverse scalar twist. -/
def restrictU (he : (G.coneAction s).Equivariant Y π) :
    Untwist K G.H →ₐ[K] Untwist K Y.firstInvariants :=
  mapU (restrictCup he)

theorem restrictU_equivariant :
    PointEquivariant (G.cupUntwist s) (firstUntwist Y s) (restrictU he) := by
  intro g x
  unfold AffineGroup.cupUntwist firstUntwist
  rw [AlgebraAction.untwist_act, AlgebraAction.untwist_act]
  apply (Untwist.of K _).symm.injective
  apply Subtype.ext
  change π (G.evalH (G.cupAction.act g x.val)) =
    Y.firstInvariants.val ((firstAction Y s).act g (restrictCup he x.val))
  rw [← AlgebraAction.Equivariant.on_act (first_equivariant Y s)]
  change π (G.evalH (G.cupAction.act g x.val)) = Y.act g (π (G.evalH x.val))
  rw [AlgebraAction.Equivariant.on_act he, AlgebraAction.Equivariant.on_act (G.evalH_rational s)]

omit [IsAlgClosed K] in
theorem restrictU_hits_squares (hπ : Function.Surjective π) :
    ∀ v : Untwist K Y.firstInvariants, ∃ x, restrictU he x = v ^ 2 := by
  intro v
  obtain ⟨a, ha⟩ := hπ v.val.val
  obtain ⟨x, hx⟩ := G.evalH_squares a
  refine ⟨Untwist.of K _ x, ?_⟩
  apply (Untwist.of K _).symm.injective
  apply Subtype.ext
  change π (G.evalH x) = v.val.val ^ 2
  rw [hx, map_pow, ha]

omit [IsAlgClosed K] in
/-- Homogeneity of the actual vanishing ideal implies that the projection
to each degree descends to the coordinate algebra of the cone. -/
theorem cone_proj_kernel (π : G.Cone →ₐ[K] S)
    (hcone : IsHomogeneousConeIdeal G (RingHom.ker π.toRingHom)) :
    ∀ q c, π c = 0 → π ((coneGradingReg G).proj q c) = 0 := by
  intro q c hc
  obtain ⟨N, f, hf, hsum⟩ := hcone c hc
  rw [hsum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hh : conePart G (j : ℤ) (f j) := by
    rw [conePart, ite_eq_left (by omega), Int.toNat_natCast]
    exact (hf j (Finset.mem_range.mp hj)).1
  rw [(coneGradingReg G).on_pure hh]
  split
  · exact (hf j (Finset.mem_range.mp hj)).2
  · exact map_zero _

def locusGrading (π : G.Cone →ₐ[K] S) (hπ : Function.Surjective π)
    (hcone : IsHomogeneousConeIdeal G (RingHom.ker π.toRingHom)) :
    Grading (algebraMap K S) (imagePart (conePart G) π) :=
  imageGrading (coneGradingReg G) π hπ (cone_proj_kernel π hcone)

omit [IsAlgClosed K] in
theorem locus_standard (π : G.Cone →ₐ[K] S) (hπ : Function.Surjective π)
    (hcone : IsHomogeneousConeIdeal G (RingHom.ker π.toRingHom)) :
    StandardGraded K (locusGrading π hπ hcone) :=
  image_standard (coneGradingReg G) π (standardGraded_cone G) hπ (cone_proj_kernel π hcone)

/-- The grading used on `A_Z` is the one inherited as a subring of `k[Z]`. -/
abbrev firstPart (Y : G.AlgebraAction S) (π : G.Cone →ₐ[K] S) (q : ℤ) (x : Y.firstInvariants) :=
  imagePart (conePart G) π q x.val

theorem restrictCup_pure (red : G.Reductive) (q : ℤ) (x : G.H) (hx : x ∈ G.cupDegree q) :
    firstPart Y π q (restrictCup he x) := by
  let _ := ((theoremA K).at_group G red).cohomology_ring.domain
  have hinj : Function.Injective G.evalH := G.evalH_injective_iff.mpr inferInstance
  exact ⟨_, (evalH_graded_iff_conePart G hinj q x).mp hx, rfl⟩

def firstGrading (red : G.Reductive) (he : (G.coneAction s).Equivariant Y π)
    (hπ : Function.Surjective π) (hcone : IsHomogeneousConeIdeal G (RingHom.ker π.toRingHom))
    (hs : Function.Surjective (restrictU he)) :
    Grading (algebraMap K Y.firstInvariants) (firstPart Y π) :=
  subGrading G.internalGrading (locusGrading π hπ hcone) (restrictCup he) Y.firstInvariants.val
    (fun x => by
      obtain ⟨u, hu⟩ := hs (Untwist.of K _ x)
      exact ⟨u.val, congrArg Untwist.val hu⟩)
    Subtype.val_injective (restrictCup_pure he red)

end Invariants

end CharTwo.AstraSprint.Orbit
