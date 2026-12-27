import PhaseTwo.ACCorner
import PhaseTwo.ACShear

/-! # From identities of columns on points to arbitrary test algebras -/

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


omit [CharP K 2] [Algebra.FiniteType K A]

variable {R U : Type} [CommRing R] [Algebra K R] [CommRing U] [Algebra K U]

def testGeneric (G : AffineGroup K A) : G.Point A[X] :=
  Point.extend CAlgHom G.generic

def specialize (g : G.Point R) (t : R) : A[X] →ₐ[K] R :=
  { eval₂RingHom g.eval.toRingHom t with
    commutes' := fun x => by
      change eval₂ _ _ _ = _
      rw [Polynomial.algebraMap_apply,eval₂_C,AlgHom.toRingHom_eq_coe]
      exact g.eval.commutes x }

omit [IsAlgClosed K] in
theorem specialize_X (g : G.Point R) (t : R) : specialize g t X = t := eval₂_X _ _

omit [IsAlgClosed K] in
theorem specialize_generic (g : G.Point R) (t : R) :
    Point.extend (specialize g t) (testGeneric G) = g := by
  apply Point.ext
  ext a
  rw [testGeneric,Point.extend_eval,Point.extend_eval,CAlgHom_apply,generic_eval]
  exact eval₂_C _ _

theorem generic_ext (sep : G.separating) {u v : A[X]}
    (h : ∀ (g : G.Point K) (t : K), specialize g t u = specialize g t v) : u = v := by
  ext n
  apply sep
  intro g
  have he : u.map g.eval.toRingHom = v.map g.eval.toRingHom := by
    apply Polynomial.funext
    intro t
    rw [eval_map,eval_map]
    exact h g t
  exact (coeff_map g.eval.toRingHom n).symm.trans
    ((congrArg (fun q : K[X] => q.coeff n) he).trans (coeff_map g.eval.toRingHom n))

omit [IsAlgClosed K] in
theorem Letter.eval_map (l : Letter) (e : R →+* U) (t : R) (u : Vec R) (i : Fin 8) :
    e (l.act t u i) = l.act (e t) (fun j => e (u j)) i := by
  cases l <;> fin_cases i <;> simp [Letter.act]

variable {p : Generators G} {f : Vec A}

def Generators.FieldColumn (p : Generators G) (f : Vec A) : Prop :=
  ∀ (l : Letter) (t : K) (x : G.Point K),
    evaluate (p.elem K l t * x) f = l.act t (evaluate x f)

def Generators.FieldFixed (p : Generators G) (a : A) : Prop :=
  ∀ (l : Letter) (t : K) (x : G.Point K), (p.elem K l t * x).eval a = x.eval a

theorem Generators.FieldFixed.fixed {u : A} (h : p.FieldFixed u) (sep : G.separating) :
    p.Fixed u := by
  intro R _ _ l t x
  have he : (p.elem A[X] l X * testGeneric G).eval u = (testGeneric G).eval u := by
    apply generic_ext sep
    intro g z
    rw [← Point.extend_eval,← Point.extend_eval,map_mul,p.natural,specialize_X,
      specialize_generic,h]
  have h' := congrArg (specialize x t) he
  rwa [← Point.extend_eval,← Point.extend_eval,map_mul,p.natural,specialize_X,
    specialize_generic] at h'

theorem Generators.FieldColumn.column (h : p.FieldColumn f) (sep : G.separating) :
    p.Column f := by
  intro R _ _ l t x
  funext i
  have he : (p.elem A[X] l X * testGeneric G).eval (f i) =
      l.act X (evaluate (testGeneric G) f) i := by
    apply generic_ext sep
    intro g z
    rw [← Point.extend_eval,map_mul,p.natural,specialize_X,specialize_generic]
    have hmap := l.eval_map (specialize g z).toRingHom X (evaluate (testGeneric G) f) i
    change specialize g z _ = l.act (specialize g z X)
      (fun j => specialize g z (evaluate (testGeneric G) f j)) i at hmap
    rw [← evaluate_extend,specialize_X,specialize_generic] at hmap
    exact (congrFun (h l z g) i).trans hmap.symm
  have hmap := l.eval_map (specialize x t).toRingHom X (evaluate (testGeneric G) f) i
  change specialize x t _ = l.act (specialize x t X)
    (fun j => specialize x t (evaluate (testGeneric G) f j)) i at hmap
  rw [← evaluate_extend,specialize_X,specialize_generic,← he,← Point.extend_eval,
    map_mul,p.natural,specialize_X,specialize_generic] at hmap
  exact hmap

end
end CharTwo.PhaseTwo.AC
