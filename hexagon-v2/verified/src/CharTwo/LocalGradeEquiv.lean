import CharTwo.LocalBound

/-!
# The graded algebra isomorphism in the equality case

The comparison identifies classes of order n with the degree-n part
of the iterated cohomology. It respects constants and products.
-/

namespace CharTwo.Local
noncomputable section
open Symbol MvPolynomial Frontier.Lift

section
variable {R K : Type} [CommRing R] (W : ℕ → Ideal R) [Filtration W] (p : Ideal R) [p.IsPrime]

theorem locGr_proj (n : ℕ) (x : Gr W) :
    proj (loc W p) n (locGr W p x) = locGr W p (proj W n x) := by
  induction x using gr_induction W with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | hom i a ha =>
    rw [locGr_term, proj_term, proj_term]
    split
    · exact (locGr_term W p ha).symm
    · exact (map_zero _).symm

theorem locGr_homogeneous (hp : p = W 1) (hm : p.IsMaximal) (n : ℕ) (x : Gr W) :
    locGr W p x ∈ homogeneous (loc W p) n ↔ x ∈ homogeneous W n := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := locGr_surjective W p hp hm z
    exact ⟨y, locGr_injective W p hp hm ((locGr_proj W p n y).symm.trans hz)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, locGr_proj W p n z⟩

variable (K) [Field K] [Algebra K R]

def locGrAlgEquiv (hp : p = W 1) (hm : p.IsMaximal) : Gr W ≃ₐ[K] Gr (loc W p) :=
  AlgEquiv.ofRingEquiv (f := locGrEquiv W p hp hm) fun c => by
    rw [gr_algebraMap, gr_algebraMap]
    change locGr W p (term W 0 (algebraMap K R c) (mem_zero _ _)) = _
    rw [locGr_term]
    exact term_congr _ (IsScalarTower.algebraMap_apply K R (Localization.AtPrime p) c).symm


/-- The grade subgroups on the localized ring. -/
abbrev homLoc := homogeneous (loc W p)

theorem transport_grading (hp : p = W 1) (hm : p.IsMaximal)
    {B : Type} [CommRing B] [Algebra K B] (e : Gr W ≃ₐ[K] B) (H : ℕ → B → Prop)
    (h : ∀ n x, x ∈ homogeneous W n ↔ H n (e x)) :
    ∃ f : Gr (loc W p) ≃ₐ[K] B, (∀ x, f (locGr W p x) = e x) ∧
      ∀ n (x : Gr (loc W p)), x ∈ homLoc W p n ↔ H n (f x) := by
  let l := locGrAlgEquiv K W p hp hm
  refine ⟨l.symm.trans e, ?_, ?_⟩
  · intro x
    change e (l.symm (l x)) = _
    rw [AlgEquiv.symm_apply_apply]
  · intro n x
    obtain ⟨y, rfl⟩ := l.surjective x
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, ← h]
    exact locGr_homogeneous W p hp hm n y

end

namespace Split
variable {ι K : Type} [Field K] [CharP K 2] [Finite ι] (P : Split ι K)

theorem π_scalar (c : K) : P.π (algebraMap K P.CycleGr c) = algebraMap K P.E₂ c := by
  rw [π_apply, gr_algebraMap, leading_term]
  change P.pageClass (homogeneousComponent 0 (C c)) = _
  have hc : P.Closed (C c) := by
    rw [C_eq_algebraMap]
    exact ⟨P.d₀.map_algebraMap c, 0, by rw [Derivation.map_algebraMap, map_zero]⟩
  rw [hom_component_self (isHomogeneous_C _ _), pageClass_eq _ hc, label]
  have h : P.rep (C c) hc = algebraMap K P.induced.cycles c :=
    Subtype.ext (P.cls₁.commutes c)
  rw [h, P.induced.cls.commutes]

omit [Finite ι] [CharP K 2] in
theorem ν_scalar (c : K) : P.ν (algebraMap K P.CycleGr c) = algebraMap K P.ClassGr c := by
  rw [gr_algebraMap, gr_algebraMap, ν, grClass_term]
  exact term_congr _ (P.D.cls.commutes c)

omit [Finite ι] [CharP K 2] in
theorem homogeneous_lift {n : ℕ} {x : P.ClassGr} (hx : x ∈ homogeneous (A := P.D.H) P.classFiltration n) :
    ∃ z : P.D.cycles, ∃ hz : z ∈ P.cycleFiltration n,
      P.ν (term P.cycleFiltration n z hz) = x := by
  obtain ⟨a, ha, rfl⟩ := (mem_homogeneous _).mp hx
  obtain ⟨z, hz, rfl⟩ := (mem_L _ _).mp ha
  exact ⟨z, hz, grClass_term _ _ hz⟩

/-- Page-two degree measured in the polynomial grading of the chart. -/
def InDegree (n : ℕ) (a : P.E₂) : Prop :=
  ∃ x : Q ι K, x.IsHomogeneous n ∧ P.Closed x ∧ P.pageClass x = a

variable [IsDomain P.E₂] (d : ℕ) (h₂ : ringKrullDim P.E₂ < ↑(d+1))
    (hpt : ↑d ≤ ringKrullDim P.AtPoint)
include h₂ hpt

theorem classGr_equiv :
    ∃ e : P.ClassGr ≃ₐ[K] P.E₂, (∀ r, e (P.ν r) = P.π r) ∧
      ∀ n (x : P.ClassGr), x ∈ homogeneous (A := P.D.H) P.classFiltration n ↔ P.InDegree n (e x) := by
  obtain ⟨hc, _, ⟨e, he⟩, _⟩ := P.recover d h₂ hpt
  let f := AlgEquiv.ofRingEquiv (R := K) (f := e) fun c => by
    rw [← P.ν_scalar, he, P.π_scalar]
  refine ⟨f, he, ?_⟩
  intro n x
  constructor
  · intro hx
    obtain ⟨z, hz, rfl⟩ := P.homogeneous_lift hx
    let y := homogeneousComponent n z.val
    have hy : P.Closed y := P.closed_of_cycle (Orders.actual_cycle P.good (P.term_actual hz))
    refine ⟨y, component_hom _ _, hy, ?_⟩
    change _ = e _
    rw [he, π_apply, leading_term]
  · rintro ⟨y, hy, hy', eq⟩
    have ha := (hc n y).mp (P.cycle_of_homogeneous hy' hy)
    obtain ⟨z, hz, hz'⟩ := P.actual_term ha
    let r := term P.cycleFiltration n z hz
    have hr : P.ν r = x := by
      apply e.injective
      rw [he, π_apply, show P.leading r = y from (P.leading_term hz).trans hz']
      exact eq
    rw [← hr]
    exact (mem_homogeneous _).mpr ⟨_, _, (grClass_term _ _ hz).symm⟩

set_option maxHeartbeats 400000 in
/-- Graded algebra comparison for the actual localization. -/
theorem local_graded :
    ∃ e : P.LocalGr ≃ₐ[K] P.E₂, (∀ r, e (locGr (R := P.D.H) P.classFiltration P.pointIdeal (P.ν r)) = P.π r) ∧
      ∀ n (x : P.LocalGr), x ∈ homLoc (R := P.D.H) P.classFiltration P.pointIdeal n ↔ P.InDegree n (e x) := by
  obtain ⟨e, he, hgrade⟩ := P.classGr_equiv d h₂ hpt
  obtain ⟨f, hf, hg⟩ := transport_grading (R := P.D.H) K P.classFiltration P.pointIdeal
    P.pointIdeal_eq P.point_maximal e P.InDegree hgrade
  exact ⟨f, fun r => (hf (P.ν r)).trans (he r), hg⟩

end Split
end
end CharTwo.Local
