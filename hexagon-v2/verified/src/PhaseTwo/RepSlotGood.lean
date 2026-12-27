import PhaseTwo.RepSlotStep

/-!
# A good subrepresentation has full face sections
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex CharTwo.Symbol
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.DefectGood _root_.PhaseTwo.Orbit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {J : Finset F.P}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    (u : Upper d J X) (e : Rows d J X) (r : Retract X Y)

variable (f : C →ₗ[K] B) (hf : Function.Injective f)
    (he : ∀ g y, f (Y.act g y) = X.act g (f y))

omit [Infinite K] in
include he in
theorem stable_image {T : Submodule K C}
    (h : ∀ g : G.Point K, ∀ y ∈ T, Y.act g y ∈ T) :
    ∀ g : G.Point K, ∀ x ∈ T.map f, X.act g x ∈ T.map f := by
  rintro g _ ⟨y,hy,rfl⟩
  exact ⟨_,h g _ hy,he g y⟩

include hf he in
theorem mapped_step {S T : Submodule K C} (h : d.GoodStep Y S T) :
    d.GoodStep X (S.map f) (T.map f) := by
  obtain ⟨hl,ht,h⟩ := h
  refine ⟨Submodule.map_mono hl,stable_image f he ht,?_⟩
  rcases h with rfl | ⟨a,ha,q,hq,hk,hg⟩
  · exact Or.inl rfl
  let t := Submodule.equivMapOfInjective f hf T
  have hv (x : T.map f) : f (t.symm x).val = x.val :=
    congrArg Subtype.val (t.apply_symm_apply x)
  refine Or.inr ⟨a,ha,q.comp t.symm.toLinearMap,
    hq.comp t.symm.surjective,fun x => ?_,fun g x => ?_⟩
  · rw [LinearMap.comp_apply,hk]
    refine ⟨fun hx => ⟨_,hx,hv x⟩,?_⟩
    rintro ⟨y,hy,hy'⟩
    exact (hf (hy'.trans (hv x).symm)) ▸ hy
  refine Eq.trans ?_ (hg g (t.symm x))
  apply congrArg q
  apply Subtype.ext
  apply hf
  exact (hv _).trans (by rw [he,hv])

include u e hf he in
theorem full_stage [IsAlgClosed K] (p : d.SectionData) (hex : d.Expansion)
    (fin : ∀ a, Module.Finite K (d.nabla a)) (Q : d.GoodFiltration Y) (n : ℕ) :
    FullSlots u e ((Q.stage n).map f) := by
  induction n with
  | zero =>
    rw [Q.zero,Submodule.map_bot]
    exact slots_bot u e
  | succ n ih =>
    have hs : Weights.Stable X.rep.onPoints ((Q.stage n).map f) := by
      intro g x hx
      rw [X.act_rep]
      exact stable_image f he (Q.stable n) g x hx
    exact slots_step ih hex p hs fin (mapped_step f hf he
      ⟨Q.mono (Nat.le_succ _),Q.stable _,Q.factor _⟩)

include u e hf he in
theorem full_slots [IsAlgClosed K] (p : d.SectionData) (hex : d.Expansion)
    (fin : ∀ a, Module.Finite K (d.nabla a)) (Q : d.GoodFiltration Y) :
    FullSlots u e f.range := by
  rintro i ⟨y,hy⟩ v
  obtain ⟨n,hn⟩ := Q.exhaustive y
  obtain ⟨x,⟨z,_,hz⟩,hx⟩ := full_stage u e f hf he p hex fin Q n i ⟨y,hn,hy⟩ v
  exact ⟨x,⟨z,hz⟩,hx⟩


end PhaseTwo.Rep
