import PhaseTwo.CoverAscentLaurent

/-!
# Extending a maximal torus and its commutator property

Closedness is preserved by extending the defining ideal. A larger torus
over the extension would centralize the original torus on ground points,
so the scheme centralizer calculation gives maximality after extension.
-/
namespace PhaseTwo.CoverAscent
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.DerivedCover
open scoped TensorProduct commutatorElement
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {Y : AffineGroup K B} {π : Y.Hom G}

variable (L : Type) [Field L] [Algebra K L] {r : ℕ}

def scalar (f : G.SplitMap r) : (G.extendField L).SplitMap r where
  hom S _ _ := by
    let := Algebra.compHom S (algebraMap K L)
    let := IsScalarTower.of_compHom K L S
    exact (G.restrictPoint L S).symm.toMonoidHom.comp (f.hom S)
  natural := by
    intro R S _ _ _ _ p t
    let := Algebra.compHom R (algebraMap K L)
    let := Algebra.compHom S (algebraMap K L)
    let := IsScalarTower.of_compHom K L R
    let := IsScalarTower.of_compHom K L S
    apply (G.restrictPoint L S).injective
    change G.restrictPoint L S (Point.extend p ((G.restrictPoint L R).symm (f.hom R t))) =
      G.restrictPoint L S ((G.restrictPoint L S).symm (f.hom S _))
    rw [G.restrictPoint_natural,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
    exact f.natural (p.restrictScalars K) t

theorem scalar_closed {f : G.SplitMap r} (hf : f.ClosedImmersion) :
    (scalar L f).ClosedImmersion := by
  obtain ⟨hi,I,hI⟩ := hf
  refine ⟨fun S _ _ => ?_,I.map (Scalar.incl K L A),fun S _ _ x => ?_⟩
  · let := Algebra.compHom S (algebraMap K L)
    let := IsScalarTower.of_compHom K L S
    exact (G.restrictPoint L S).symm.injective.comp (hi S)
  let := Algebra.compHom S (algebraMap K L)
  let := IsScalarTower.of_compHom K L S
  rw [Ideal.map_le_iff_le_comap]
  change _ ↔ I ≤ RingHom.ker (G.restrictPoint L S x).eval.toRingHom
  rw [← hI]
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t,((G.restrictPoint L S).apply_symm_apply (f.hom S t)).symm⟩
  rintro ⟨t,ht⟩
  refine ⟨t,?_⟩
  change (G.restrictPoint L S).symm (f.hom S t) = x
  rw [ht,MulEquiv.symm_apply_apply]

theorem scalar_restrict (f : G.SplitMap r) {S : Type} [CommRing S] [α : Algebra K S]
    [Algebra L S] [IsScalarTower K L S] (t : Fin r → Sˣ) :
    G.restrictPoint L S ((scalar L f).hom S t) = f.hom S t := by
  have he : α = Algebra.compHom S (algebraMap K L) :=
    Algebra.algebra_ext _ _ fun c => IsScalarTower.algebraMap_apply K L S c
  subst α
  let := Algebra.compHom S (algebraMap K L)
  let := IsScalarTower.of_compHom K L S
  exact (G.restrictPoint L S).apply_symm_apply (f.hom S t)

section
variable [Infinite K]

def scalar_torus (T : G.Torus r) : (G.extendField L).Torus r :=
  (scalar_closed L T.splitMap_closed).torus

theorem scalar_ground (T : G.Torus r) (t : TorusPoints L r) :
    G.restrictPoint L L ((scalar_torus L T).τ t) = T.splitMap.hom L t := by
  exact scalar_restrict L T.splitMap t

theorem scalar_base (T : G.Torus r) (t : TorusPoints K r) :
    base L (T.τ t) =
      G.restrictPoint L L ((scalar_torus L T).τ
        (fun i => Units.map (algebraMap K L).toMonoidHom (t i))) := by
  rw [scalar_ground,← T.splitMap_ground]
  exact T.splitMap.natural (Algebra.ofId K L) t

end

theorem scalar_word {f : G.SplitMap r}
    (hw : ∀ (S : Type) [CommRing S] [Algebra K S] (t : Fin r → Sˣ),
      f.hom S t ∈ _root_.commutator (G.Point S))
    (S : Type) [CommRing S] [Algebra L S] (t : Fin r → Sˣ) :
    (scalar L f).hom S t ∈ _root_.commutator ((G.extendField L).Point S) := by
  let := Algebra.compHom S (algebraMap K L)
  let := IsScalarTower.of_compHom K L S
  exact map_mem (G.restrictPoint L S).symm.toMonoidHom (hw S t)

section
variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

theorem scalar_maximal (red : G.Reductive) {T : G.Torus r} (hT : T.Maximal) :
    (scalar_torus L T).Maximal := by
  intro n U hU
  refine le_antisymm ?_ hU
  intro x hx
  have hc : G.restrictPoint L L x ∈ (T.splitMap.hom L).range := by
    apply Rep.centralizer_torus red hT
    intro t
    rw [scalar_base,← map_mul,← map_mul]
    exact congrArg (G.restrictPoint L L) (Rep.commute_range U hx (hU ⟨_,rfl⟩)).eq
  obtain ⟨t,ht⟩ := hc
  exact ⟨t,(G.restrictPoint L L).injective ((scalar_ground L T t).trans ht)⟩

theorem extended_torus_word [Infinite L] (hs : Semisimple G) (hc : SimplyConnected G) :
    ∃ (r : ℕ) (T : (G.extendField L).Torus r), T.Maximal ∧
      ∀ (S : Type) [CommRing S] [Algebra L S] (t : Fin r → Sˣ),
        T.splitMap.hom S t ∈ _root_.commutator ((G.extendField L).Point S) := by
  obtain ⟨r,U,hU,hw⟩ := torus_word hs hc
  refine ⟨r,scalar_torus L U,scalar_maximal L hs.reductive hU,?_⟩
  unfold scalar_torus
  rw [SplitMap.ClosedImmersion.recover]
  exact scalar_word L hw

end
end
end PhaseTwo.CoverAscent
