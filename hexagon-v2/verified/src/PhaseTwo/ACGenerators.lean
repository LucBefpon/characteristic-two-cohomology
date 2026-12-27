import PhaseTwo.ACFieldColumn

/-! # Folded simple-root generators on every algebra -/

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


variable {R U : Type} [CommRing R] [Algebra K R] [CommRing U] [Algebra K U]
  (p : d.RootGroups)

def rootElement (p : F.Parameter a) (t : R) : G.Point R :=
  Point.extend (aeval t) p.path

def signedElement (p : d.RootGroups) (i : Node d) (pos : Bool) (t : R) : G.Point R :=
  if pos then rootElement (rootAt p i).plus t else rootElement (rootAt p i).minus t

def outerWord (p : d.RootGroups) (L : List (Node d)) (pos : Bool) (t : R) : G.Point R :=
  (L.map fun i => signedElement p i pos t).prod

section
omit [CharP K 2] [Algebra.FiniteType K A]

theorem rootElement_map (e : R →ₐ[K] U) (p : F.Parameter a) (t : R) :
    Point.extend e (rootElement p t) = rootElement p (e t) := by
  apply Point.ext
  ext x
  rw [rootElement,rootElement,Point.extend_eval,Point.extend_eval,Point.extend_eval,
    aeval_algHom_apply]

theorem rootElement_k (q : F.Parameter a) (t : K) : rootElement q t = q.u t := by
  rw [← q.path_at]
  apply Point.ext
  ext x
  rw [rootElement,Point.extend_eval,Point.specializeAt_eval,aeval_def]
  rfl

theorem signedElement_map (e : R →ₐ[K] U) (i : Node d) (pos : Bool) (t : R) :
    Point.extend e (signedElement p i pos t) = signedElement p i pos (e t) := by
  cases pos <;> simp only [signedElement,Bool.false_eq_true,ite_false,ite_true,rootElement_map]

theorem outerWord_map (e : R →ₐ[K] U) (L : List (Node d)) (pos : Bool) (t : R) :
    Point.extend e (outerWord p L pos t) = outerWord p L pos (e t) := by
  induction L with
  | nil => exact map_one _
  | cons i L ih =>
    change Point.extend e (signedElement p i pos t * outerWord p L pos t) =
      signedElement p i pos (e t) * outerWord p L pos (e t)
    rw [map_mul,signedElement_map,ih]

def generators (p : d.RootGroups) (m : Node d) (L : List (Node d)) : Generators G where
  elem R _ _ l t := match l with
    | .sm => outerWord p L false t
    | .sp => outerWord p L true t
    | .lm => rootElement (rootAt p m).minus t
    | .lp => rootElement (rootAt p m).plus t
  natural := by
    intro R U _ _ _ _ e l t
    cases l
    · exact outerWord_map _ _ _ _ _
    · exact outerWord_map _ _ _ _ _
    · exact rootElement_map _ _ _
    · exact rootElement_map _ _ _

theorem gen_short_minus (m : Node d) (L : List (Node d)) (t : K) :
    (generators p m L).elem K .sm t = (L.map fun i => (rootAt p i).minus.u t).prod := by
  simp [generators,outerWord,signedElement,rootElement_k]

theorem gen_short_plus (m : Node d) (L : List (Node d)) (t : K) :
    (generators p m L).elem K .sp t = (L.map fun i => (rootAt p i).plus.u t).prod := by
  simp [generators,outerWord,signedElement,rootElement_k]

theorem gen_long_minus (m : Node d) (L : List (Node d)) (t : K) :
    (generators p m L).elem K .lm t = (rootAt p m).minus.u t :=
  rootElement_k _ _

theorem gen_long_plus (m : Node d) (L : List (Node d)) (t : K) :
    (generators p m L).elem K .lp t = (rootAt p m).plus.u t :=
  rootElement_k _ _

end

omit [Algebra.FiniteType K A] in
theorem act_eval (q : F.Parameter a) (t : K) (x : G.Point K) (f : A) :
    (q.u t * x).eval f = x.eval (G.regularL (q.u t) f) := by
  rw [action_eval,linePoly_eval]

omit [Algebra.FiniteType K A] in
theorem neutral_fixed (m : Node d) (L : List (Node d)) {f : A}
    (h : ∀ i : Node d, Neutral (rootAt p i) f) : (generators p m L).FieldFixed f := by
  intro l t x
  cases l with
  | sm =>
    rw [gen_short_minus]
    induction L generalizing x with
    | nil => simp
    | cons i L ih =>
      rw [List.map_cons,List.prod_cons,mul_assoc,act_eval,(h i).down,ih]
  | sp =>
    rw [gen_short_plus]
    induction L generalizing x with
    | nil => simp
    | cons i L ih =>
      rw [List.map_cons,List.prod_cons,mul_assoc,act_eval,(h i).up,ih]
  | lm => rw [gen_long_minus,act_eval,(h m).down]
  | lp => rw [gen_long_plus,act_eval,(h m).up]

end
end CharTwo.PhaseTwo.AC
