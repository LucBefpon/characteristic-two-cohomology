import JointEightTheorem
import FrobBridgeMain
import QuotAtlasCoaction

/-! Comparison on the original localized opens. The tests below refer to
the same marked operators as the extension theorems. -/
noncomputable section
namespace EveCommon
open CategoryTheory TopologicalSpace Char2Atlas QuotAtlas TargetBridge FrobBridge
open FrobBridge.Space CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen JointEight
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 150000

variable {K A R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {red : G.Reductive} {B : G.Flag} {d : B.Data}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {k : S →ₐ[K] A}
    {C : R →+ R} {D : S →+ S} {H : Further X} {I : Further Y}

section Source
variable (m : SourceAndTargets red d X j C H)
    (Q : Type) [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q] [IsFractionRing R Q]

-- The localized germ and the corresponding fraction germ differ by an
-- algebra equivalence. In particular one is a unit exactly when the other is.
private theorem source_mem {U : Set R} (Z : Set (zariski U)) (W : Opens (zariski U))
    (s : (openSpec K (zariski U)).obj W) :
    s ∈ (absoluteSpace (openSpec K (zariski U))).ideal Z W ↔
      (sourceIso K Q U).hom.app W s ∈ (source K Q U).ideal Z W := by
  refine (mem_ideal (X := absoluteSpace (openSpec K (zariski U))) (Z := Z)
    (U := W) (s := s)).trans (Iff.trans ?_ (mem_ideal (X := source K Q U)
      (Z := Z) (U := W) (s := (sourceIso K Q U).hom.app W s)).symm)
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,
    IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  exact not_congr (isUnit_map_iff (Fractions.atBase K Q x.val.val) (s.val x)).symm

private theorem source_stable {Z : Set (zariski (charts j))}
    (h : Stable (sourceEquiv (onSource m Q)) Z) : Stable (marked m) Z := by
  intro W s hs
  apply (source_mem Q Z W _).mpr
  rw [(along_iff _ _ _).mp (marked_along Q m)]
  exact h W _ ((source_mem Q Z W s).mp hs)

/-- On the localized sheaf itself, before specifying any immersion. -/
def SourceCompatibility : Prop :=
  letI := m.choose
  let O := zariski (charts j)
  let ρ := translatedOpen (FractionRing R) (onSource_spec m (FractionRing R)).choose
  (∀ r, sectionsOf (marked m) ⊤ (openSection K ⊤ r) = openSection K ⊤ (C r)) ∧
  (∀ Z : Set O, IsClosed Z → (∀ v, Set.MapsTo (ρ v).hom.pt Z Z) → Stable (marked m) Z) ∧
  (∀ Z : IrreducibleCloseds O, Order.coheight Z = 1 →
    (∀ v ∈ B.plus, Set.MapsTo (ρ v).hom.pt (Z : Set O) (Z : Set O)) →
    Stable (marked m) (Z : Set O))

theorem source_compatibility : SourceCompatibility m := by
  let := m.choose
  let E := FractionRing R
  have h := (onSource_spec m E).choose_spec.2.2.2.2
  exact ⟨marked_coords m,fun Z hc hv => source_stable m E (h.1 Z hc (fun v _ => hv v)),
    fun Z hc hv => source_stable m E (h.2.1 Z hc hv)⟩

/-- Pull the affine operator back to the actual marked open, with arbitrary
models of both fraction fields. -/
theorem marked_ambient (p : S →ₐ[K] R) (b : Base.Splits d Y D) (c : Base.Splits d X C)
    (h : Attached p b c m)
    (E : Type) [Field E] [Algebra K E] [Algebra S E] [IsScalarTower K S E] [IsFractionRing S E] :
    Along ((sourceIso K Q (charts j)).inv ≫ toAmbient E Q p (charts j))
      (marked m) (baseEquiv K S E (onSpec b E)) :=
  (marked_inverse m Q).comp (h E Q).2.2.2.1
end Source

section Maps
variable {U : Set R} {V : Set S} (E Q : Type)
    [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [Field Q] [Algebra K Q] [Algebra S Q] [IsScalarTower K S Q] [IsFractionRing S Q]

/-- The change of coordinates on fractions is the map of the original opens. -/
private theorem localized_map (p : R →ₐ[K] S)
    (h : Set.MapsTo (PrimeSpectrum.comap p.toRingHom) (locus V) (locus U)) :
    (sourceIso K Q V).inv ≫ overCoordinates p h E Q ≫ (sourceIso K E U).hom =
      arrow (openMap (U := U) (V := V) p (fun x => h x.property)) := by
  let f := openMap (U := U) (V := V) p (fun x => h x.property)
  have hg : Gives (coordinateMap p h E Q) ((IsScalarTower.toAlgHom K S Q).comp p) := by
    intro x r
    rw [coordinateMap_app]
    rfl
  unfold overCoordinates
  rw [hg.unique (openMap_gives E Q p (fun x : zariski V => h x.property) (U := U))]
  refine hom_ext rfl (heq_of_eq ?_)
  funext W
  apply RingHom.ext
  intro s
  exact (congrArg (openCompare K Q (preimage f.cont W)).symm
    (openRinged_app E Q f W s)).trans (AlgEquiv.symm_apply_apply _ _)

private theorem arrow_comp {L M N : Type} [TopologicalSpace L] [TopologicalSpace M]
    [TopologicalSpace N] {P : LRS K L} {T : LRS K M} {Z : LRS K N}
    (i : LRS.Hom T P) (u : LRS.Hom Z T) :
    arrow (i.comp u) = arrow u ≫ arrow i := by
  refine hom_ext rfl (heq_of_eq ?_)
  funext W
  apply RingHom.ext
  intro s
  apply Z.ext
  intro z hz
  exact ((i.comp u).pull_germ z hz s).trans
    ((u.pull_germ z hz (i.pull W s)).trans (congrArg (u.map z) (i.pull_germ _ hz s))).symm
end Maps

variable {e : R ≃ₐ[K] S} (hm : Matched X Y j k e)
    (m : SourceAndTargets red d X j C H) (n : SourceAndTargets red d Y k D I)

/-- The pullback uses the specified algebra equivalence and its matched opens. -/
def changeOfMark :=
  openMap (U := charts j) (V := charts k) e.toAlgHom (fun x => forward e hm.2.2.1 x.property)

section Eligibility
open PrimeSpectrum Algebra.TensorProduct
open scoped TensorProduct

private theorem id_stalk {Z : Space} {f : Z ⟶ Z} (h : f = 𝟙 Z) (z : Z.pts) :
    Function.Bijective (stalkMap f z) := by
  subst f
  have hi : stalkMap (𝟙 Z) z = RingHom.id (Z.stalk z) :=
    (stalk_exists _ _).unique (stalk_exists _ _).exists.choose_spec (fun _ _ _ => rfl)
  rw [hi]
  exact Function.bijective_id

private theorem iso_immersion {T L : Type} [TopologicalSpace T] [TopologicalSpace L]
    {P : LRS K T} {N : LRS K L} (f : LRS.Hom P N)
    (s : absoluteSpace P ≅ absoluteSpace N) (hs : s.hom = arrow f) : f.IsOpenImmersion := by
  have left (x : T) : s.inv.pt (s.hom.pt x) = x :=
    congrArg (fun g : absoluteSpace P ⟶ absoluteSpace P => g.pt x) s.hom_inv_id
  have right (y : L) : s.hom.pt (s.inv.pt y) = y :=
    congrArg (fun g : absoluteSpace N ⟶ absoluteSpace N => g.pt y) s.inv_hom_id
  let e : T ≃ₜ L := ⟨⟨s.hom.pt,s.inv.pt,left,right⟩,s.hom.cont,s.inv.cont⟩
  refine ⟨?_,fun x => ?_⟩
  · have h : Topology.IsOpenEmbedding s.hom.pt := e.isOpenEmbedding
    rw [hs] at h
    exact h
  suffices h : Function.Bijective (stalkMap s.hom x) by
    rw [hs,arrow_stalk] at h
    exact h
  constructor
  · have h (y : L) : Function.Injective (stalkMap s.hom (s.inv.pt y)) := by
      have k := id_stalk s.inv_hom_id y
      rw [stalkMap_comp] at k
      exact fun _ _ eq => k.1 (congrArg (stalkMap s.inv y) eq)
    have k := h (s.hom.pt x)
    rw [left] at k
    exact k
  · have k := id_stalk s.hom_inv_id x
    rw [stalkMap_comp] at k
    intro r
    obtain ⟨t,ht⟩ := k.2 r
    exact ⟨stalkMap s.inv (s.hom.pt x) t,ht⟩

variable {T : Type} [CommRing T] [Algebra K T] {U : Set R} {V : Set S} {W : Set T}

omit [CharP K 2] in
private theorem sub_comp (p : R →ₐ[K] S) (q : S →ₐ[K] T)
    (hq : ∀ z : zariski W, comap q.toRingHom z.val ∈ zariski V) :
    ((Spec.map p).comp (openSpec.sub K (zariski V))).comp (openMap q hq) =
      (Spec.map (q.comp p)).comp (openSpec.sub K (zariski W)) :=
  (congrArg (LRS.Hom.comp (Spec.map p)) (openMap_sub q hq)).trans
    (congrArg (fun f => LRS.Hom.comp f (openSpec.sub K (zariski W)))
      ((Spec.chart K R).map_comp p q))

omit [CharP K 2] in
private theorem open_comp (p : R →ₐ[K] S) (q : S →ₐ[K] T)
    (hp : ∀ y : zariski V, comap p.toRingHom y.val ∈ zariski U)
    (hq : ∀ z : zariski W, comap q.toRingHom z.val ∈ zariski V) :
    (openSpec.sub K (zariski U)).comp ((openMap p hp).comp (openMap q hq)) =
      (Spec.map (q.comp p)).comp (openSpec.sub K (zariski W)) :=
  (congrArg (fun f => LRS.Hom.comp f (openMap q hq)) (openMap_sub p hp)).trans (sub_comp p q hq)

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem product_mem (G : AffineGroup K A) (U : Set R) (z : PrimeSpectrum (R ⊗[K] A)) :
    z ∈ locus (overGroup G U) ↔ comap (includeLeft : R →ₐ[K] R ⊗[K] A).toRingHom z ∈ locus U := by
  change z ∈ zariski (overGroup G U) ↔ _ ∈ zariski U
  rw [mem_zariski,mem_zariski]
  constructor
  · rintro ⟨_,⟨r,hr,rfl⟩,h⟩
    exact ⟨r,hr,h⟩
  · rintro ⟨r,hr,h⟩
    exact ⟨_,⟨r,hr,rfl⟩,h⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- The tensor map over the matched open keeps the same product, action,
and target. The two projections and the coaction determine the three squares. -/
private theorem change_equivariant {L J : Type} [TopologicalSpace L] [TopologicalSpace J]
    {P : LRS K L} {M : LRS K J} {b : Binary P (Spec K A) M} {a : LRS.Hom M P}
    {i : LRS.Hom (openSpec K (zariski (charts j))) P}
    (he : TargetBridge.Equivariant X b a i) :
    TargetBridge.Equivariant Y b a (i.comp (changeOfMark hm)) := by
  obtain ⟨hx,w,hl,hr,ha⟩ := he
  let l : S →ₐ[K] S ⊗[K] A := includeLeft
  let r : A →ₐ[K] S ⊗[K] A := includeRight
  let f := productMap (l.comp e.toAlgHom) r
  have fl : f.comp (includeLeft : R →ₐ[K] R ⊗[K] A) = l.comp e.toAlgHom :=
    AlgHom.ext (product_left _ _)
  have fr : f.comp (includeRight : A →ₐ[K] R ⊗[K] A) = r := AlgHom.ext (product_right _ _)
  have fa : f.comp X.ρ = Y.ρ.comp e.toAlgHom := by
    rw [tensor_action,fl,fr,← Y.point_universal]
    exact (hm.2.1 l (⟨r⟩ : G.Point (S ⊗[K] A))).symm
  have h (z : PrimeSpectrum (S ⊗[K] A)) :
      comap f.toRingHom z ∈ locus (overGroup G (charts j)) ↔ z ∈ locus (overGroup G (charts k)) := by
    rw [product_mem,product_mem]
    change comap (f.comp (includeLeft : R →ₐ[K] R ⊗[K] A)).toRingHom z ∈ locus (charts j) ↔ _
    rw [fl]
    exact Set.ext_iff.mp hm.2.2.1 (comap l.toRingHom z)
  have hy : comap Y.ρ.toRingHom ⁻¹' locus (charts k) = locus (overGroup G (charts k)) := by
    ext z
    refine (Set.ext_iff.mp hm.2.2.1 (comap Y.ρ.toRingHom z)).symm.trans ?_
    change comap (Y.ρ.comp e.toAlgHom).toRingHom z ∈ locus (charts j) ↔ _
    rw [← fa]
    exact (Set.ext_iff.mp hx (comap f.toRingHom z)).trans (h z)
  have hv (z : zariski (overGroup G (charts k))) :
      comap f.toRingHom z.val ∈ zariski (overGroup G (charts j)) := (h z.val).mpr z.property
  let v := openMap f hv
  have h₁ : (OpenProduct.fst G (charts j)).comp v =
      (changeOfMark hm).comp (OpenProduct.fst G (charts k)) := by
    apply (openSpec.sub_open K _).mono
    unfold OpenProduct.fst v changeOfMark
    erw [open_comp,open_comp,fl]
  have h₂ : (OpenProduct.snd G (charts j)).comp v = OpenProduct.snd G (charts k) := by
    unfold OpenProduct.snd v
    erw [sub_comp,fr]
  have h₃ : (OpenProduct.action X hx).comp v = (changeOfMark hm).comp (OpenProduct.action Y hy) := by
    apply (openSpec.sub_open K _).mono
    unfold OpenProduct.action v changeOfMark
    erw [open_comp,open_comp,fa]
  exact ⟨hy,w.comp v,
    (congrArg (fun g => LRS.Hom.comp g v) hl).trans (congrArg (LRS.Hom.comp i) h₁),
    (congrArg (fun g => LRS.Hom.comp g v) hr).trans h₂,
    (congrArg (fun g => LRS.Hom.comp g v) ha).trans (congrArg (LRS.Hom.comp i) h₃)⟩
end Eligibility

/-- The marked operators correspond. Precomposition preserves the extension
test on the very same target and takes eligible embeddings to eligible
embeddings, with the given product and action. -/
def Transport : Prop :=
  Along (arrow (changeOfMark hm)) (marked n) (marked m) ∧
  (∀ {T : Type} [TopologicalSpace T] {P : LRS K T}
    (i : LRS.Hom (openSpec K (zariski (charts j))) P) (φ : (absoluteSpace P).FromFrob),
    Along (arrow (i.comp (changeOfMark hm))) (marked n) φ ↔ Along (arrow i) (marked m) φ) ∧
  ∀ {T J : Type} [TopologicalSpace T] [TopologicalSpace J] {P : LRS K T} {M : LRS K J}
    {b : Binary P (Spec K A) M} {a : LRS.Hom M P} {i : LRS.Hom (openSpec K (zariski (charts j))) P},
    i.IsOpenImmersion → TargetBridge.Equivariant X b a i →
    (i.comp (changeOfMark hm)).IsOpenImmersion ∧ TargetBridge.Equivariant Y b a (i.comp (changeOfMark hm))

theorem transport (he : ∀ r, D (e r) = e (C r)) : Transport hm m n := by
  let := m.choose
  let := n.choose
  let E := FractionRing R
  let Q := FractionRing S
  let s := (sourceIso K Q (charts k)).symm ≪≫
    coordinateIso E Q e hm.2.2.1 ≪≫ sourceIso K E (charts j)
  have hs : s.hom = arrow (changeOfMark hm) := localized_map E Q _ (forward e hm.2.2.1)
  have a : Along s.hom (marked n) (marked m) :=
    (marked_inverse n Q).comp ((iso_along E Q e hm.2.2.1 he
      (onSource_coords m E) (onSource_coords n Q)).comp (marked_along E m))
  have b : Along s.inv (marked m) (marked n) :=
    ((marked_inverse m E).comp (along_over e.symm.toAlgHom (backward e hm.2.2.1)
      (inverse_action he) (onSource_coords n Q) (onSource_coords m E))).comp (marked_along Q n)
  refine ⟨hs ▸ a,?_,?_⟩
  · intro T _ P i φ
    rw [arrow_comp,← hs]
    refine ⟨fun h => ?_,fun h => a.comp h⟩
    have c := b.comp h
    rw [← Category.assoc,Iso.inv_hom_id,Category.id_comp] at c
    exact c
  · intro T J _ _ P M prod act i hi h
    have hu := iso_immersion (changeOfMark hm) s hs
    exact ⟨⟨hi.emb.comp hu.emb,fun x => (hu.iso x).comp (hi.iso _)⟩,change_equivariant hm h⟩

/-- Equality for the unique operators returned by the two extension tests. -/
theorem Transport.same_target {hm : Matched X Y j k e}
    {m : SourceAndTargets red d X j C H} {n : SourceAndTargets red d Y k D I}
    (h : Transport hm m n) {T : Type} [TopologicalSpace T] {P : LRS K T}
    {i : LRS.Hom (openSpec K (zariski (charts j))) P}
    {ψ φ : (absoluteSpace P).FromFrob}
    (a : ∀ τ, Along (arrow i) (marked m) τ ↔ τ = ψ)
    (b : ∀ τ, Along (arrow (i.comp (changeOfMark hm))) (marked n) τ ↔ τ = φ) : ψ = φ :=
  (b ψ).mp ((h.2.1 i ψ).mpr ((a ψ).mpr rfl))

#print axioms source_compatibility
#print axioms marked_ambient
#print axioms transport
#print axioms Transport.same_target
end EveCommon
end
