import CharTwo.BarAugmentation
import CharTwo.BarCohomology

/-!
# Functoriality of normalized bar cohomology

An augmentation-preserving algebra homomorphism restricts to
`augmentationMap` on augmentation ideals. Pullback of normalized cochains
gives the contravariant graded algebra map on cohomology.
-/

namespace CharTwo.Bar
noncomputable section

variable {K V W U : Type*} [Field K]
  [NonUnitalRing V] [Module K V] [NonUnitalRing W] [Module K W]
  [NonUnitalRing U] [Module K U]

namespace Raw
variable (F : V →ₙₐ[K] W)

theorem multi_pull {f : List W → K} (hf : Multi f) :
    Multi (fun l : List V => f (l.map F)) := by
  intro l r
  simp only [List.map_append, List.map_cons]
  constructor
  · intro x y
    rw [map_add]
    exact (hf _ _).map_add _ _
  · intro c x
    rw [map_smul]
    exact (hf _ _).map_smul _ _

theorem cup_pull (f g : List W → K) (l : List V) :
    cup f g (l.map F) = cup (fun r => f (r.map F)) (fun r => g (r.map F)) l := by
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, cup_cons, cup_cons, ih]
    rfl

theorem d_pull (f : List W → K) (l : List V) :
    d f (l.map F) = d (fun r => f (r.map F)) l := by
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, d_cons, d_cons, ih]
    congr 1
    cases l <;> simp

end Raw

def cochainMap (F : V →ₙₐ[K] W) : Cochain K W →ₐ[K] Cochain K V where
  toFun f := ⟨fun l => f (l.map F), Raw.multi_pull F f.multi, by
    obtain ⟨n, hn⟩ := f.bounded
    exact ⟨n, fun l hl => hn (l.map F) (by simpa using hl)⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' f g := Cochain.ext (Raw.cup_pull F f.val g.val)
  map_one' := by
    ext l
    cases l <;> rfl
  commutes' c := by
    ext l
    cases l <;> rfl

@[simp] theorem cochainMap_apply (F : V →ₙₐ[K] W) (f : Cochain K W) (l : List V) :
    cochainMap F f l = f (l.map F) := rfl

theorem cochainMap_mem (F : V →ₙₐ[K] W) {f : Cochain K W} {p : ℕ}
    (hf : f ∈ piece K W p) : cochainMap F f ∈ piece K V p :=
  fun l hl => mem_piece.mp hf (l.map F) (by simpa using hl)

variable [IsScalarTower K V V] [SMulCommClass K V V]
  [IsScalarTower K W W] [SMulCommClass K W W]
  [IsScalarTower K U U] [SMulCommClass K U U]

theorem d_cochainMap (F : V →ₙₐ[K] W) (f : Cochain K W) :
    d K V (cochainMap F f) = cochainMap F (d K W f) :=
  Cochain.ext fun l => (Raw.d_pull F f.val l).symm

def mapCycles (F : V →ₙₐ[K] W) : cycles K W →ₐ[K] cycles K V :=
  ((cochainMap F).comp (cycles K W).val).codRestrict (cycles K V) <| by
    intro z
    change d K V (cochainMap F z.val) = 0
    rw [d_cochainMap, d_cycle, map_zero]

def map (F : V →ₙₐ[K] W) : H K W →ₐ[K] H K V :=
  Ideal.Quotient.liftₐ (boundaries K W) ((cls K V).comp (mapCycles F)) <| by
    rintro z ⟨f, hf⟩
    apply cls_eq_zero_iff.mpr
    exact ⟨cochainMap F f, (d_cochainMap F f).trans (congrArg (cochainMap F) hf)⟩

@[simp] theorem map_cls (F : V →ₙₐ[K] W) (z : cycles K W) :
    map F (cls K W z) = cls K V (mapCycles F z) := rfl

theorem map_mem_degree (F : V →ₙₐ[K] W) {x : H K W} {p : ℕ}
    (hx : x ∈ degree K W p) : map F x ∈ degree K V p := by
  obtain ⟨z, hz, rfl⟩ := mem_degree.mp hx
  exact mem_degree.mpr ⟨mapCycles F z, cochainMap_mem F hz, rfl⟩

@[simp] theorem map_id :
    map (NonUnitalAlgHom.id K V) = AlgHom.id K (H K V) := by
  ext x
  obtain ⟨z, rfl⟩ := cls_surjective K V x
  rw [map_cls, AlgHom.id_apply]
  apply congrArg (cls K V)
  apply Subtype.ext
  apply Cochain.ext
  intro l
  change z.val (l.map id) = z.val l
  rw [List.map_id]

theorem map_comp (F : V →ₙₐ[K] W) (G : W →ₙₐ[K] U) :
    map (G.comp F) = (map F).comp (map G) := by
  ext x
  obtain ⟨z, rfl⟩ := cls_surjective K U x
  rw [map_cls, AlgHom.comp_apply, map_cls, map_cls]
  apply congrArg (cls K V)
  apply Subtype.ext
  apply Cochain.ext
  intro l
  change z.val (l.map (G ∘ F)) = z.val ((l.map F).map G)
  rw [List.map_map]

/-- Normalized bar cohomology of an augmented algebra. -/
abbrev augmented {A : Type*} [Ring A] [Algebra K A] (ε : A →ₐ[K] K) :=
  H K (augmentationIdeal ε)

/-- Pullback under a morphism of augmented algebras. -/
def augmentedMap {A B : Type*} [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    {ε : A →ₐ[K] K} {η : B →ₐ[K] K} (F : A →ₐ[K] B) (hF : ∀ a, η (F a) = ε a) :
    augmented η →ₐ[K] augmented ε := map (augmentationMap F hF)

end
end CharTwo.Bar
