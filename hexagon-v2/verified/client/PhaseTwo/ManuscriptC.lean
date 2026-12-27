import CharTwo.DirectA
import PhaseTwo.COrderAction
import PhaseTwo.COrderDegree
import PhaseTwo.EtaleNeighborhood
import PhaseTwo.CHilbert
import PhaseTwo.RepCFaceCharacter

/-!
# Theorem C with the maps from Theorem A

The upper row of the symbol square uses the external direct sum of
successive order quotients and derived Ext. The bottom row uses the
order induced from the entire group closure, and polynomial degree on
the Lie closure. Each arrow to the bottom row is onto, degree by degree.
-/
namespace PhaseTwo.Manuscript
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.Symbol
open CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.TangentAndRees
open CharTwo.ExtensionA204.FaceAndDoubleRees CharTwo.Extension.FaceData
open Orbit _root_.PhaseTwo.Span Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

def restrictOrder (red : G.Reductive) (x : Null G) :
    G.OrderSum →ₐ[K] Gr (orderAtOne red x) :=
  (fromGr red x).comp G.orderSumEquiv.toAlgHom

theorem restrictOrder_strict (red : G.Reductive) (x : Null G)
    (q : ℕ) (b : Gr (orderAtOne red x)) :
    b ∈ grade K (orderAtOne red x) q ↔
      ∃ a ∈ G.orderSummand q, restrictOrder red x a = b := by
  rw [fromGr_strict]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨a,rfl⟩ := G.orderSumEquiv.surjective a
    exact ⟨a,(G.orderSumEquiv_grade q a).mp ha,rfl⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨_,(G.orderSumEquiv_grade q a).mpr ha,rfl⟩

/-- The three comparisons commute with restriction for any maps
satisfying the representative formulas in A. -/
theorem restrictOrder_maps (red : G.Reductive) (x : Null G) (m : Direct.Maps G red.smooth) :
    (∀ a, (fromExt red x a).val = quotient x.property (m.cup a).val) ∧
    (∀ t, (fromTate red x t).val = groupRes red x (m.tate t).val) ∧
    ∀ b, actualSymbols red x (restrictOrder red x b) = fromExt red x (m.symbol b) := by
  rw [Direct.unique red m]
  refine ⟨fromExt_val red x,?_,fun b => fromGr_square red x (G.orderSumEquiv b)⟩
  intro t
  exact congrArg (groupRes red x) (evalT_eq_tateEvaluation red t)

structure Descent (red : G.Reductive) (x : Null G) : Prop where
  comparison : ∀ m : Direct.Maps G red.smooth,
    (∀ a, (fromExt red x a).val = quotient x.property (m.cup a).val) ∧
    (∀ t, (fromTate red x t).val = groupRes red x (m.tate t).val) ∧
    ∀ b, actualSymbols red x (restrictOrder red x b) = fromExt red x (m.symbol b)
  onto : Function.Surjective (fromExt red x) ∧ Function.Surjective (fromTate red x) ∧
    Function.Surjective (restrictOrder red x)
  polynomial_degree : ∀ q z, z ∈ polynomial red x q ↔ ∃ a ∈ G.FirstExtq q, fromExt red x a = z
  filtered : ∀ q b, b ∈ orderAtOne red x q ↔ ∃ t ∈ G.F q, fromTate red x t = b
  graded : ∀ q b, (actualSymbols red x b ∈ polynomial red x q ↔ b ∈ grade K (orderAtOne red x) q) ∧
    (b ∈ grade K (orderAtOne red x) q ↔ ∃ a ∈ G.orderSummand q, restrictOrder red x a = b)
  actions : G.extAction.Equivariant (onLieRing red x) (fromExt red x) ∧
    G.tateAction.Equivariant (onGroupRing red x) (fromTate red x) ∧
    ∃ Y : G.AlgebraAction (Gr (orderAtOne red x)), InducedOrder red x Y ∧
      RationalIso Y (onLieRing red x) (actualSymbols red x) ∧
      ∀ X : G.AlgebraAction G.OrderSum, G.OrderInduced X → X.Equivariant Y (restrictOrder red x)
  lifted : ∃! e : lieRing red x ≃ₐ[K] groupRing red x, RestrictedSplitting red x e ∧
    (∀ a, e (fromExt red x a) = fromTate red x (splitting red a)) ∧
    ∀ q b, b ∈ polynomial red x q → ∃ h : e b ∈ orderAtOne red x q,
      actualSymbols red x (term (orderAtOne red x) q (e b) h) = b

theorem descent (red : G.Reductive) (x : Null G) : Descent red x := by
  obtain ⟨Y,hi,he,hY⟩ := order_action red x
  obtain ⟨W,hW,_⟩ := red.extSymbol_rational
  obtain ⟨e,hs,hu⟩ := unique_restriction red x
  refine ⟨restrictOrder_maps red x,
    ⟨fromExt_surj red x,fromTate_surj red x,(fromGr_surj red x).comp G.orderSumEquiv.surjective⟩,
    polynomial_lift red x,order_is_image red x,
    fun q b => ⟨actualSymbols_degree red x q b,restrictOrder_strict red x q b⟩,
    ⟨fromExt_rational red x,fromTate_rational red x,Y,hi,he,?_⟩,
    e,⟨hs,hs.ext_square,hs.term⟩,fun _ he' => hu _ he'.1⟩
  intro X hX
  apply equivariant_action.mpr
  intro u z
  exact (Equivariant.on_rep (hY W hW) u (G.orderSumEquiv z)).trans
    (congrArg (fromGr red x) (Equivariant.on_rep ((orderInduced_iff hW).mp hX) u z))

structure Closures (red : G.Reductive) {F : G.Flag} (d : F.Data) : Prop where
  orbits : OrbitClosures.{u} red d
  restriction : ∀ x, Descent red x
  products : ∀ (x x₀ : Null G) (c : GroupCoord red x →ₐ[K] K) (Lx : Coord x.property →ₐ[K] K),
    c.comp (groupRestrict red x) = (expPoint red x₀).val.eval →
    Lx.comp (lieRestrict x) = G.model.atVector x₀.val →
    (expPoint red x₀).val ≠ 1 → EtaleNeighborhood.SchemeProducts d x₀ c Lx
  characters : ∀ x, ∃! J : Finset F.P, OppositionStable d J ∧
    FaceConclusion.{u} red d J (lieAct red x) (lieU red x) ∧
    FaceConclusion.{u} red d J (groupAction red x) (groupU red x) ∧
    Rep.SchemeFaceCharacter red d x J

theorem theoremC (red : G.Reductive) :
    Nonempty G.Flag ∧ ∀ F : G.Flag, Nonempty F.Data ∧ ∀ d : F.Data, Closures.{u} red d := by
  obtain ⟨hF,hd⟩ := root_data_existence K G red
  refine ⟨hF,fun F => ⟨hd F,fun d => ?_⟩⟩
  obtain ⟨h,hp⟩ := EtaleNeighborhood.theoremC_neighborhoods.{u} red d
  exact ⟨h,descent red,hp,Rep.scheme_face_character.{u} red d⟩

end
end PhaseTwo.Manuscript
