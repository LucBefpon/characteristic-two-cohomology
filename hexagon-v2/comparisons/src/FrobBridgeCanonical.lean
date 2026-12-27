import FrobBridgeTranslation

/-! Characteristic-two B-canonicity in the module category.  The
coefficient is a single module map independent of both the parameter
and the open. The ring scalar is on the input of that map. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace Char2Atlas Space
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.ManuscriptEmbedding (translate)
open PhaseTwo.ManuscriptEmbedding.ChartModel (translate_mul translate_one)
noncomputable section
set_option autoImplicit false

variable {K E A R Y : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {B : G.Flag} {d : B.Data}

/-- The action and constants will be those of the actual atlas or supplied sheaf. -/
structure Canonical (d : B.Data) {S : Space} (ρ : G.Point K → (S ≅ S))
    (c : K → S.obj ⊤) (ψ : S.FromFrob) : Prop where
  retract : unit S.absolute ≫ ψ = 𝟙 S.structureModule
  torus : ∀ t : TorusPoints K B.rank, Along (ρ (B.T.τ t)).hom ψ ψ
  root : ∀ b ∈ simpleRoots d.roots, ∀ u : d.Root b, ∃ τ : S.FromFrob,
    ∀ t : K, Along (ρ (u.plus.u t)).hom (pencil ψ τ (c t)) ψ

variable [Field E] [Algebra K E] [TopologicalSpace Y]
    [CommRing R] [Algebra K R] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {X : G.AlgebraAction R} {L : Y → Subalgebra K E} [∀ y, IsLocalRing (L y)]
    (r : Representatives L) (α : Action X L)

theorem translate_iff (g : G.Point K) (σ τ : Operator L 1) :
    Along (translation α r g).hom (operatorEquiv r τ) (operatorEquiv r σ) ↔
    ∀ U (s : Sec L U), α.conjugateAt g σ U s = τ.app U s := by
  rw [along_iff]
  change (∀ U (s : Sec L U), α.pullSection g U (σ.app U s) =
    τ.app _ (α.pullSection g U s)) ↔ _
  constructor
  · intro h U s
    have i : U ≤ α.pre g (α.pre g⁻¹ U) := by
      intro x hx
      change α.move g⁻¹ (α.move g x) ∈ U
      rwa [α.undo]
    have he : restrict i (α.pullSection g _ (α.pullSection g⁻¹ U s)) = s := by
      apply sec_ext
      intro x
      change translate X E g (translate X E g⁻¹
        (s.val ⟨α.move g⁻¹ (α.move g x.val),i x.property⟩)) = s.val x
      rw [←translate_mul,mul_inv_cancel,translate_one]
      exact congrArg s.val (Subtype.ext (α.undo _ _))
    have eq := congrArg (restrict i) (h _ (α.pullSection g⁻¹ U s))
    rw [τ.natural,he] at eq
    exact eq
  · intro h U s
    exact (conjugate_pull α g σ U s).symm.trans (h _ _)

theorem translate_sections_iff (g : G.Point K) (σ : Operator L 1) (τ : (atlas L r).FromFrob) :
    Along (translation α r g).hom τ (operatorEquiv r σ) ↔
      ∀ U (s : Sec L U), α.conjugateAt g σ U s = sectionsOf τ U s :=
  translate_iff r α g σ ((operatorEquiv r).symm τ)

theorem atlas_pencil (σ τ : Operator L 1) (t : K) (U : Opens Y) (s : Sec L U) :
    sectionsOf (pencil (operatorEquiv r σ) (operatorEquiv r τ)
      (algebraMap K (Sec L ⊤) t)) U s =
      σ.app U s + τ.app U (t • s) := by
  rw [Algebra.smul_def]
  exact rfl

theorem canonical_iff (σ : Operator L 1) :
    Canonical d (translation α r) (algebraMap K (Sec L ⊤)) (operatorEquiv r σ) ↔
    α.Canonical d σ := by
  constructor
  · intro h
    refine ⟨(retract_iff_one _).mp h.retract,
      fun t => (translate_iff r α _ σ σ).mp (h.torus t),?_⟩
    intro b hb u
    obtain ⟨τ,ht⟩ := h.root b hb u
    refine ⟨(operatorEquiv r).symm τ,fun t U s => ?_⟩
    exact ((translate_sections_iff r α _ σ _).mp (ht t) U s).trans
      (atlas_pencil r σ ((operatorEquiv r).symm τ) t U s)
  · intro h
    refine ⟨(retract_iff_one _).mpr h.one,fun t => (translate_iff r α _ σ σ).mpr (h.torus t),?_⟩
    intro b hb u
    obtain ⟨τ,ht⟩ := h.root b hb u
    refine ⟨operatorEquiv r τ,fun t => (translate_sections_iff r α _ σ _).mpr ?_⟩
    exact fun U s => (ht t U s).trans (atlas_pencil r σ τ t U s).symm

#print axioms translate_iff
#print axioms atlas_pencil
#print axioms canonical_iff

end
end FrobBridge
