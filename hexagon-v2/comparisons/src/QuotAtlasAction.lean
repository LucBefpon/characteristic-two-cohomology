import QuotAtlasImage
import QuotAtlasRestriction
import CharTwo.VertexOrbitOpenAction

/-! The action descended from left multiplication agrees on *all* test
rings with the restriction of the given affine action. On the atlas,
the right point action is pullback by geometric inverse translation. -/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen Char2Atlas PrimeSpectrum
open PhaseTwo.ManuscriptEmbedding (translate_base)
noncomputable section
set_option autoImplicit false

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {X : G.AlgebraAction R} {j : R →ₐ[K] A}
    {U : Set R} {h : Covers j (charts j)} {J : G.SubgroupEquations}

theorem action_formula (hj : X.Equivariant G.leftRegular j)
    (m : Homogeneous J (parameter G h)) (g : G.Point S) (p : Test K (charts j) S) :
    (m.act g p).val = X.point p.val g⁻¹ := by
  obtain ⟨T,_,_,l,x,hl,he,_⟩ := m.cover p
  have lhs : l.comp (m.act g p).val = (Point.extend l g * x).eval.comp j := by
    have ha := m.act_nat l g p
    rw [he,m.act_map] at ha
    exact congrArg Subtype.val ha
  have rhs : l.comp (X.point p.val g⁻¹) = (Point.extend l g * x).eval.comp j := by
    rw [X.point_extend,map_inv,show l.comp p.val = x.eval.comp j from congrArg Subtype.val he,
      ←hj x.eval _,G.leftRegular_point,inv_inv]
  exact AlgHom.ext fun r => hl.injective (DFunLike.congr_fun (lhs.trans rhs.symm) r)

theorem point_formula (hj : X.Equivariant G.leftRegular j)
    (m : Homogeneous J (parameter G h)) (g : G.Point K) (p : Test K (charts j) S) :
    (m.act (base S g)⁻¹ p).val = p.val.comp (X.act g) := by
  rw [action_formula hj,inv_inv,AlgebraAction.act,X.point_extend,extend_base]
  rfl

def translateFunction (m : Homogeneous J (parameter G h)) (g : G.Point K) :
    global (represented K (charts j)) →ₐ[K] global (represented K (charts j)) where
  toFun f := ⟨fun B p => atPoint (P := represented K (charts j)) f.val (m.act (base B.ring g)⁻¹ p),by
    intro S T _ _ _ _ l p
    have e := f.property l (m.act (base S g)⁻¹ p)
    rw [m.act_nat,map_inv,extend_base] at e
    exact e⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem translate_coord (hj : X.Equivariant G.leftRegular j)
    (m : Homogeneous J (parameter G h)) (g : G.Point K) (r : R) :
    translateFunction m g (restrictGlobal K (charts j) r) = restrictGlobal K (charts j) (X.act g r) := by
  apply Subtype.ext
  funext L p
  exact DFunLike.congr_fun (point_formula hj m g p) r

theorem open_nonempty (h : Covers j U) (G : AffineGroup K A) :
    (zariski U : Set (PrimeSpectrum R)).Nonempty := by
  obtain ⟨M,hM⟩ := Ideal.exists_maximal K
  exact ⟨_, (covers_iff _ _).mp (h.comp G.ε) ⟨M,hM.isPrime⟩⟩

variable [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

theorem invariant_image (hj : X.Equivariant G.leftRegular j)
    (hi : Set.range (comap j.toRingHom) = locus U) :
    (Base.action X E).Invariant ⊤ (zariski U : Set (PrimeSpectrum R)) := by
  intro g _ p hp
  obtain ⟨q,rfl⟩ := hi.symm.subset hp
  apply hi.subset
  refine ⟨comap (G.leftRegular.act g).toRingHom q, PrimeSpectrum.ext ?_⟩
  ext r
  change G.leftRegular.act g (j r) ∈ q.asIdeal ↔ j (X.act g r) ∈ q.asIdeal
  rw [hj.on_act]

theorem pull_coord (hs : (Base.action X E).Invariant ⊤ (zariski U : Set (PrimeSpectrum R)))
    (g : G.Point K) (r : R) :
    (Base.action X E).pullTo g (U := zariski U) (V := zariski U)
      (fun _ hp => hs g (Subgroup.mem_top _) hp)
      (Sections.comparison E U (restrictGlobal K U r)) =
    Sections.comparison E U (restrictGlobal K U (X.act g r)) :=
  sec_ext fun _ => translate_base (X := X) (E := E) g r

#print axioms action_formula
#print axioms translate_coord
#print axioms invariant_image
#print axioms pull_coord

end
end QuotAtlas
