import PhaseTwo.ManuscriptLateSOOrdinary

/-! # Corollary 12.4, untwisted isotropic frames for the quadratic cover -/
namespace PhaseTwo.ManuscriptLate.Spin
open SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
open scoped Matrix
open Pf (Rect select Polys evaluation pointV)
open CharTwo.AffineGroup.Representation
attribute [local instance] Sp.finite

def frames (g : Sp.Mat n R) := g.val * E n R
def mates (g : Sp.Mat n R) := g.val * F n R

def edge (n r : ℕ) (R : Type) [CommRing R] : Small n R :=
  Matrix.of fun i j => if i.val < r ∧ j.val < r ∧ i ≠ j then 1 else 0

def mark (n r : ℕ) (alt : Bool) (R : Type) [CommRing R] : Fin n → R :=
  if alt then 0 else Sp.units r

def part (r : ℕ) (Y : Rect n R) := Y * edge n r R * Y.transpose
def vector (r : ℕ) (alt : Bool) (Y : Rect n R) := Y.mulVec (mark n r alt R)

def sample [Algebra K R] (g : Sp.Mat n R) (r : ℕ) (alt : Bool) : Polys K n →ₐ[K] R :=
  evaluation K (part r (frames g)) (vector r alt (frames g))

theorem frames_map (f : R →+* S) (g : Sp.Mat n R) :
    (frames g).map f = frames (Sp.Mat.map n f g) := by
  rw [frames,Matrix.map_mul,E_map]; rfl

theorem mates_map (f : R →+* S) (g : Sp.Mat n R) :
    (mates g).map f = mates (Sp.Mat.map n f g) := by
  rw [mates,Matrix.map_mul,F_map]; rfl

theorem edge_map (f : R →+* S) (n r : ℕ) : (edge n r R).map f = edge n r S := by
  ext i j
  simp [edge,apply_ite f]

theorem mark_map (f : R →+* S) (n r : ℕ) (alt : Bool) :
    (fun i => f (mark n r alt R i)) = mark n r alt S := by
  cases alt <;> ext <;> simp [mark,Sp.units,apply_ite f]

theorem part_map (f : R →+* S) (Y : Rect n R) (r : ℕ) :
    (part r Y).map f = part r (Y.map f) := by
  rw [part,Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map,edge_map]; rfl

theorem vector_map (f : R →+* S) (Y : Rect n R) (r : ℕ) (alt : Bool) :
    (fun i => f (vector r alt Y i)) = vector r alt (Y.map f) := by
  rw [vector,vector,← mark_map f n r alt]
  ext i
  simp [Matrix.mulVec,dotProduct]

theorem sample_map [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S)
    (g : Sp.Mat n R) (r : ℕ) (alt : Bool) :
    φ.comp (sample g r alt) = sample (Sp.Mat.map n φ.toRingHom g) r alt := by
  rw [sample,Pf.eval_comp]
  change evaluation K ((part r (frames g)).map φ.toRingHom)
    (fun i => φ.toRingHom (vector r alt (frames g) i)) = _
  rw [part_map,vector_map,frames_map]; rfl

theorem test_eq [CharP K 2] (g : Sp.Mat n K) (r : ℕ) (alt : Bool) :
    test g r alt (K := K) = sample (Sp.Mat.map n (frobenius K 2) g) r alt := by
  have h : edge n r K = mask n r K := Matrix.ext fun i j => (mask_apply n r K i j).symm
  rw [test_data,sample,part,h,vector,← frames_map]
  rfl

abbrev generic (K : Type) [Field K] (n : ℕ) :=
  Sp.points K n (Sp.Coord K n) (Sp.group K n).generic

theorem map_generic [Algebra K R] (g : Sp.Mat n R) :
    Sp.Mat.map n (Sp.evaluate K g).toRingHom (generic K n) = g :=
  Subtype.ext (Matrix.ext fun i j => Sp.eval_entry K g i j)

theorem eval_sample [Algebra K R] (g : Sp.Mat n R) (r : ℕ) (alt : Bool) :
    (Sp.evaluate K g).comp (sample (generic K n) r alt) = sample g r alt := by
  rw [sample_map,map_generic]

theorem separated [CharP K 2] [IsAlgClosed K] {x y : Sp.Coord K n}
    (h : ∀ g : Sp.Mat n K, Sp.evaluate K g x = Sp.evaluate K g y) : x = y := by
  apply (Sp.group K n).separating_of_smooth (Sp.reductive K n).smooth
  intro g
  have he : Sp.evaluate K (Sp.points K n K g) = g.eval :=
    Sp.hom_ext fun i j => Sp.eval_entry _ _ i j
  rw [← he]
  exact h _

end
end PhaseTwo.ManuscriptLate.Spin
