import PhaseTwo.SpanNear

/-! # Recovering regular functions in an ambient algebra of arbitrary size -/

namespace PhaseTwo.Span
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {W : Submodule K G.lie} {x : Null G} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry


variable {I C : Type} [CommRing C] [Algebra K C] {f : A →ₐ[K] C}
  {p : C →ₐ[K] K} {z : I → C}

omit [CharP K 2] [IsAlgClosed K] in
theorem adjoin_finite (f : A →ₐ[K] C) (h : (Submodule.span K (Set.range z)).FG) :
    Algebra.FiniteType K (Algebra.adjoin K (Set.range f ∪ Set.range z)) := by
  apply (Subalgebra.fg_iff_finiteType _).mp
  rw [Algebra.adjoin_union]
  apply Subalgebra.FG.sup
  · change (Algebra.adjoin K (AlgHom.range f : Set C)).FG
    rw [Algebra.adjoin_eq,Subalgebra.fg_iff_finiteType]
    exact Algebra.FiniteType.of_surjective _ f.rangeRestrict_surjective
  obtain ⟨s,hs⟩ := h
  rw [← Algebra.adjoin_span K,← hs,Algebra.adjoin_span]
  exact Subalgebra.fg_adjoin_finset _

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem generates_adjoin (f : A →ₐ[K] C) (z : I → C) :
    let S := Algebra.adjoin K (Set.range f ∪ Set.range z)
    Generates (f.codRestrict S (fun a => Algebra.subset_adjoin (.inl ⟨a,rfl⟩)))
      (fun i => ⟨z i,Algebra.subset_adjoin (.inr ⟨i,rfl⟩)⟩) := by
  intro S Q hf hz ha hm b
  obtain ⟨b,hb⟩ := b
  refine Algebra.adjoin_induction (p := fun x hx => Q ⟨x,hx⟩) ?_ ?_ ?_ ?_ hb
  · rintro _ (⟨a,rfl⟩|⟨i,rfl⟩)
    · exact hf a
    · exact hz i
  · intro r
    have he : (⟨algebraMap K C r,S.algebraMap_mem r⟩ : S) =
        (f.codRestrict S (fun a => Algebra.subset_adjoin (.inl ⟨a,rfl⟩))) (algebraMap K A r) :=
      Subtype.ext (f.commutes r).symm
    rw [he]
    exact hf _
  · exact fun x y hx hy => ha ⟨x,hx⟩ ⟨y,hy⟩
  exact fun x y hx hy => hm ⟨x,hx⟩ ⟨y,hy⟩

theorem QuadraticData.local [CharP C 2] (h : QuadraticData f p z)
    (hs : ∀ i, (z i)^2 ∈ f.range) (hf : (Submodule.span K (Set.range z)).FG) (i : I) :
    z i ∈ localRange f (p.comp f) := by
  let S := Algebra.adjoin K (Set.range f ∪ Set.range z)
  let f' := f.codRestrict S (fun a => Algebra.subset_adjoin (.inl ⟨a,rfl⟩))
  let z' : I → S := fun j => ⟨z j,Algebra.subset_adjoin (.inr ⟨j,rfl⟩)⟩
  let p' := p.comp S.val
  have h' : QuadraticData f' p' z' := by
    refine ⟨h.1,fun j => ?_⟩
    obtain ⟨a,c,k,l,he⟩ := h.2 j
    exact ⟨a,c,k,l,Subtype.ext he⟩
  have hs' : ∀ j, (z' j)^2 ∈ f'.range := by
    intro j
    obtain ⟨a,ha⟩ := hs j
    exact ⟨a,Subtype.ext ha⟩
  let _ : Algebra.FiniteType K S := adjoin_finite f hf
  let _ : Nontrivial S := (p.comp S.val).toRingHom.domain_nontrivial
  let _ : CharP S 2 := charP_of_injective_ringHom (algebraMap K S).injective 2
  obtain ⟨a,ha,b,hb⟩ := h'.near (generates_adjoin f z) hs' (z' i)
  exact ⟨a,ha,b,congrArg Subtype.val hb⟩

omit [CharP K 2] [IsAlgClosed K] in
theorem finite_coords {Y V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (L : I → Module.Dual K V) (X : Y → V) :
    (Submodule.span K (Set.range fun i => fun y => L i (X y))).FG := by
  let ev : Module.Dual K V →ₗ[K] (Y → K) :=
    { toFun := fun l y => l (X y)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hle : Submodule.span K (Set.range fun i => fun y => L i (X y)) ≤ ev.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨L i,rfl⟩
  exact Module.Finite.iff_fg.mp (Module.Finite.of_injective (Submodule.inclusion hle)
    (Submodule.inclusion_injective _))

end
end PhaseTwo.Span
