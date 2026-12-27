import PhaseTwo.ACKernel

/-!
# The absolute type and étale covering condition

The kernel of the simply connected root datum is tested as a scheme.
Finite étaleness over the algebraically closed ground field says its
functor is represented by a finite product of copies of that field.
-/

namespace CharTwo.PhaseTwo.AC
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


structure RepresentsKernel (d : F.Data) (B : Type) [CommRing B] [Algebra K B] where
  point : ∀ (R : Type) [CommRing R] [Algebra K R],
    (B →ₐ[K] R) → {z : Node d → Rˣ // scTorusMap d R z = 1}
  bijective : ∀ (R : Type) [CommRing R] [Algebra K R], Function.Bijective (point R)
  natural : ∀ {R U : Type} [CommRing R] [Algebra K R] [CommRing U] [Algebra K U]
    (e : R →ₐ[K] U) (x : B →ₐ[K] R),
    (point U (e.comp x)).val = fun i => Units.map e.toRingHom.toMonoidHom ((point R x).val i)

/-- Étale simply connected covering kernel, in absolute root data. -/
def EtaleDerivedCover (d : F.Data) : Prop :=
  ∃ I : Type, Finite I ∧ Nonempty (RepresentsKernel d (I → K))

/-- Theorem D (4), tested on every absolute based root datum. -/
def TypeACEtaleCover (_red : G.Reductive) : Prop :=
  ∀ (F : G.Flag) (d : F.Data), TypeAC d ∧ EtaleDerivedCover d

section
omit [CharP K 2] [Algebra.FiniteType K A]

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]

def kernelRepresentation (d : F.Data) : RepresentsKernel d (KernelAlgebra d) where
  point R _ _ := kernelFun d R
  bijective _ _ _ := kernelFun_bijective
  natural := kernelFun_natural

def RepresentsKernel.transport (p : RepresentsKernel d B) (e : B ≃ₐ[K] C) :
    RepresentsKernel d C where
  point R _ _ x := p.point R (x.comp e.toAlgHom)
  bijective R _ _ := by
    apply (p.bijective R).comp (f := fun x : C →ₐ[K] R => x.comp e.toAlgHom)
    have hh (x : B →ₐ[K] R) : (x.comp e.symm.toAlgHom).comp e.toAlgHom = x := by ext; simp
    have hh' (x : C →ₐ[K] R) : (x.comp e.toAlgHom).comp e.symm.toAlgHom = x := by ext; simp
    constructor
    · intro x y h
      exact (hh' x).symm.trans ((congrArg (fun t : B →ₐ[K] R => t.comp e.symm.toAlgHom) h).trans (hh' y))
    · intro x
      exact ⟨x.comp e.symm.toAlgHom,hh x⟩
  natural f x := p.natural f (x.comp e.toAlgHom)

theorem RepresentsKernel.unique (p : RepresentsKernel d B) (q : RepresentsKernel d C) :
    Nonempty (B ≃ₐ[K] C) := by
  obtain ⟨f,hf⟩ := (q.bijective B).surjective (p.point B (AlgHom.id K B))
  obtain ⟨g,hg⟩ := (p.bijective C).surjective (q.point C (AlgHom.id K C))
  have hg' : f.comp g = AlgHom.id K B := by
    apply (p.bijective B).injective
    apply Subtype.ext
    rw [p.natural,hg,← q.natural,AlgHom.comp_id,hf]
  have hf' : g.comp f = AlgHom.id K C := by
    apply (q.bijective C).injective
    apply Subtype.ext
    rw [q.natural,hf,← p.natural,AlgHom.comp_id,hg]
  have hl : Function.LeftInverse f g := fun x => DFunLike.congr_fun hg' x
  have hr : Function.RightInverse f g := fun x => DFunLike.congr_fun hf' x
  exact ⟨AlgEquiv.ofBijective g ⟨hl.injective,hr.surjective⟩⟩

theorem RepresentsKernel.etale_iff (p : RepresentsKernel d B) :
    EtaleDerivedCover d ↔ SplitFiniteEtale K B := by
  constructor
  · rintro ⟨I,hI,⟨q⟩⟩
    exact ⟨I,hI,p.unique q⟩
  · rintro ⟨I,hI,⟨e⟩⟩
    exact ⟨I,hI,⟨p.transport e⟩⟩

end

omit [Algebra.FiniteType K A] in
theorem etale_iff_odd (hs : d.RootSupport) :
    EtaleDerivedCover d ↔ Odd (Nat.card (KernelChars d)) := by
  let := kernelChars_finite hs
  exact (kernelRepresentation d).etale_iff.trans diagonalizable_etale_iff

omit [Algebra.FiniteType K A] in
theorem etale_iff_saturated (hs : d.RootSupport) :
    EtaleDerivedCover d ↔ SimpleSaturated d :=
  (etale_iff_odd hs).trans (kernelChars_odd_iff hs)

theorem independent_iff_typeACEtaleCover (red : G.Reductive) :
    CascadeCorootsMod2Indep red ↔ TypeACEtaleCover red := by
  let := red.domain
  rw [independent_iff_cartan red, TypeACEtaleCover]
  apply forall_congr'
  intro F
  apply forall_congr'
  intro d
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  have hs := (rank.spaces hd).support
  rw [rowBound_iff_typeAC hs,etale_iff_saturated hs]

theorem iso_of_typeACEtaleCover (red : G.Reductive) (h : TypeACEtaleCover red) :
    ExpIsVarietyIso red :=
  iso_of_independent red ((independent_iff_typeACEtaleCover red).mpr h)

open CharTwo.AstraSprint.TheoremD

/-- Conditions (1) through (4), with the rational map allowed in either direction. -/
theorem first_four (red : G.Reductive) :
    List.TFAE [HasDominantEquivariantRationalMapSymm red, ExpIsVarietyIso red,
      ExpActsTriviallyOnKerAd red, TypeACEtaleCover red] := by
  tfae_have 1 → 4 := fun h => (independent_iff_typeACEtaleCover red).mp
    (dominantRationalSymm_implies_cascadeCorootsMod2Indep red h)
  tfae_have 4 → 2 := iso_of_typeACEtaleCover red
  tfae_have 2 → 3 := expIsVarietyIso_implies_actsTrivially red
  tfae_have 3 → 1 := fun h => (cascadeCorootsMod2Indep_iff_dominantRationalSymm red).mp
    (expActsTriviallyOnKerAd_implies_cascadeCorootsMod2Indep red h)
  tfae_finish

end
end CharTwo.PhaseTwo.AC
