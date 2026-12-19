import CharTwo.VertexTorusStructure

/-!
# Flags under a Zariski homeomorphism of groups of points

For the isogeny considered here the map on algebraically closed points
is a homeomorphism. This transports the closed Borels, and the divisible
abelian closed subgroups are tori by the power bound for centralizers.
No inverse morphism of schemes is assumed.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup
variable {K C D : Type} [Field K] [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
  {G : AffineGroup K C} {H : AffineGroup K D}

structure PointIso (G : AffineGroup K C) (H : AffineGroup K D) where
  e : G.Point K ≃* H.Point K
  pull : ∀ {Z : Set (H.Point K)}, H.Closed Z → G.Closed (e ⁻¹' Z)
  push : ∀ {Z : Set (G.Point K)}, G.Closed Z → H.Closed (e.symm ⁻¹' Z)

namespace PointIso
variable (φ : PointIso G H)

def symm : PointIso H G := ⟨φ.e.symm,φ.push,φ.pull⟩

abbrev sub := φ.e.mapSubgroup

theorem sub_apply (B : Subgroup (G.Point K)) : φ.sub B = B.map (φ.e : G.Point K →* H.Point K) := rfl

theorem symm_sub (B : Subgroup (H.Point K)) : φ.symm.sub B = φ.sub.symm B := rfl

theorem pre (B : Subgroup (G.Point K)) :
    (φ.sub B : Set (H.Point K)) = φ.e.symm ⁻¹' (B : Set (G.Point K)) := by
  rw [sub_apply,Subgroup.map_equiv_eq_comap_symm]
  rfl

theorem closed {B : Subgroup (G.Point K)} (h : G.Closed (B : Set (G.Point K))) :
    H.Closed (φ.sub B : Set (H.Point K)) := by rw [pre];exact φ.push h

theorem connected {B : Subgroup (G.Point K)} (h : G.Connected (B : Set (G.Point K))) :
    H.Connected (φ.sub B : Set (H.Point K)) := by
  refine ⟨⟨1,(φ.sub B).one_mem⟩,fun U V hu hv h1 h2 => ?_⟩
  have he : (B : Set (G.Point K)) ⊆ φ.e ⁻¹' U ∪ φ.e ⁻¹' V :=
    fun x hx => h1 ⟨x,hx,rfl⟩
  have hd : ((B : Set (G.Point K)) ∩ φ.e ⁻¹' U) ∩ φ.e ⁻¹' V = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨⟨hx,hu'⟩,hv'⟩
    have hm : φ.e x ∈ ((φ.sub B : Set (H.Point K)) ∩ U) ∩ V :=
      ⟨⟨⟨_,hx,rfl⟩,hu'⟩,hv'⟩
    exact Set.notMem_empty _ (h2 ▸ hm)
  exact (h.2 _ _ (φ.pull hu) (φ.pull hv) he hd).imp
    (fun hs => Set.image_subset_iff.mpr hs) (fun hs => Set.image_subset_iff.mpr hs)

theorem solvable {B : Subgroup (G.Point K)} (h : G.SolvableConnected B) :
    H.SolvableConnected (φ.sub B) := by
  let := h.2.2
  exact ⟨φ.closed h.1,φ.connected h.2.1,Group.isSolvable_of_surjective
    (f := (φ.e.subgroupMap B).toMonoidHom) (φ.e.subgroupMap B).surjective⟩

theorem borel {B : Subgroup (G.Point K)} (h : G.Borel B) : H.Borel (φ.sub B) := by
  refine ⟨φ.solvable h.1,fun J hJ he => ?_⟩
  have hs := φ.symm.solvable hJ
  rw [symm_sub] at hs
  have e := h.2 _ hs (φ.sub.le_symm_apply.mpr he)
  rw [←e,OrderIso.apply_symm_apply]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K D]

theorem torus (sep : H.separating) {r : ℕ} (T : G.Torus r) :
    ∃ l, ∃ R : H.Torus l, R.τ.range = φ.sub T.τ.range := by
  obtain ⟨l,R,hm⟩ := Torus.exists_maximal_in (φ.sub T.τ.range)
  obtain ⟨m,hm',hp⟩ := hm.power sep (φ.closed T.closed)
  refine ⟨l,R,le_antisymm hm.le ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,rfl⟩ := T.pow_surjective hm' hx
  rw [map_pow]
  apply hp _ ⟨y,hy,rfl⟩
  apply Subgroup.mem_centralizer_iff.mpr
  intro z hz
  obtain ⟨_,⟨t,rfl⟩,rfl⟩ := hm.le hz
  obtain ⟨u,rfl⟩ := hy
  rw [←map_mul,←map_mul,←map_mul,←map_mul,mul_comm t]

variable [Algebra.FiniteType K C]

omit [Algebra.FiniteType K D] in
theorem maximal (sep : G.separating) {r l : ℕ} {T : G.Torus r} {R : H.Torus l}
    (ht : T.Maximal) (he : R.τ.range = φ.sub T.τ.range) : R.Maximal := by
  intro k W hw
  obtain ⟨j,V,hv⟩ := φ.symm.torus sep W
  rw [he] at hw
  rw [symm_sub] at hv
  have e := ht V (by rw [hv];exact φ.sub.le_symm_apply.mpr hw)
  rw [he,←e,hv,OrderIso.apply_symm_apply]

theorem flag (sg : G.separating) (sh : H.separating) (F : G.Flag) :
    ∃ J : H.Flag, J.plus = φ.sub F.plus ∧ J.minus = φ.sub F.minus ∧
      J.T.τ.range = φ.sub F.T.τ.range := by
  obtain ⟨l,R,h⟩ := φ.torus sh F.T
  have he : φ.sub F.plus ⊓ φ.sub F.minus = R.τ.range := by
    rw [←map_inf,F.opposite,h]
  exact ⟨⟨l,R,φ.maximal sg F.maximal h,_,_,φ.borel F.positive,φ.borel F.negative,he⟩,
    rfl,rfl,h⟩

end PointIso
end
end CharTwo.PGL2
