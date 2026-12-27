import SpinTorusCriterion

/-!
# The rank-two torus of the product model in dimension four
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Symplectic
noncomputable section
open CharTwo CharTwo.AffineGroup
open Orthogonal (Slot Space vec polar mate e f polar_smul polar_vec polar_symm mate_mate)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {n : ℕ}

open PhaseTwo.CoverAscent

def repeatAt (R : Type) [CommRing R] (i : Fin 2) : (Fin 2 → Rˣ) →* (Fin 1 → Rˣ) where
  toFun t _ := t i
  map_one' := rfl
  map_mul' _ _ := rfl

variable (d : G.SplitMap 1)

def pairedHom (R : Type) [CommRing R] [Algebra K R] :
    (Fin 2 → Rˣ) →* (prodGroup G G).Point R :=
  ((prodCoordinates G G).points R).symm.toMonoidHom.comp
    (((d.hom R).comp (repeatAt R 0)).prod ((d.hom R).comp (repeatAt R 1)))

theorem left (t : Fin 2 → Rˣ) :
    (fstHom G G).point (pairedHom d R t) = d.hom R (fun _ => t 0) :=
  congrArg Prod.fst (((prodCoordinates G G).points R).apply_symm_apply
    (d.hom R (fun _ => t 0),d.hom R (fun _ => t 1)))

theorem right (t : Fin 2 → Rˣ) :
    (sndHom G G).point (pairedHom d R t) = d.hom R (fun _ => t 1) :=
  congrArg Prod.snd (((prodCoordinates G G).points R).apply_symm_apply
    (d.hom R (fun _ => t 0),d.hom R (fun _ => t 1)))

def paired : (prodGroup G G).SplitMap 2 where
  hom := pairedHom d
  natural u t := by
    apply Product.point_ext G G
    · rw [CoverCommutator.extend_point,left,left,d.natural]
    rw [CoverCommutator.extend_point,right,right,d.natural]

theorem const_one (t : Fin 1 → Rˣ) : (fun _ : Fin 1 => t 0) = t := by
  funext i
  rw [Fin.eq_zero i]

theorem pair_mem {X : Type} [Group X] {x y : X}
    (hx : x ∈ _root_.commutator X) (hy : y ∈ _root_.commutator X) :
    (x,y) ∈ _root_.commutator (X × X) := by
  have he : (x,y) = MonoidHom.inl X X x * MonoidHom.inr X X y :=
    Prod.ext (mul_one x).symm (one_mul y).symm
  rw [he]
  exact Subgroup.mul_mem _ (map_mem _ hx) (map_mem _ hy)

theorem paired_test (hd : DiagonalTest d) : DiagonalTest (paired d) := by
  constructor
  · intro i
    obtain ⟨a,ha⟩ := hd.read 0
    fin_cases i
    · refine ⟨(fstHom G G).pull a,fun t => ?_⟩
      change ((fstHom G G).point (pairedHom d K t)).eval a = _
      rw [left,ha]
      rfl
    refine ⟨(sndHom G G).pull a,fun t => ?_⟩
    change ((sndHom G G).point (pairedHom d K t)).eval a = _
    rw [right,ha]
    rfl
  · intro x hx
    change ∀ t, pairedHom d K t * x = x * pairedHom d K t at hx
    obtain ⟨s,hs⟩ := hd.central ((fstHom G G).point x) (by
      intro t
      have he := congrArg (fstHom G G).point (hx fun _ => t 0)
      rw [map_mul,map_mul,left,const_one t] at he
      exact he)
    obtain ⟨t,ht⟩ := hd.central ((sndHom G G).point x) (by
      intro t
      have he := congrArg (sndHom G G).point (hx fun _ => t 0)
      rw [map_mul,map_mul,right,const_one t] at he
      exact he)
    let u : Fin 2 → Kˣ := ![s 0,t 0]
    refine ⟨u,Product.point_ext G G ?_ ?_⟩
    · exact (left d u).trans ((congrArg (d.hom K) (const_one s)).trans hs)
    exact (right d u).trans ((congrArg (d.hom K) (const_one t)).trans ht)
  intro T _ _ t
  exact map_mem ((prodCoordinates G G).points T).symm.toMonoidHom
    (pair_mem (hd.word T (fun _ => t 0)) (hd.word T (fun _ => t 1)))

end
end PhaseTwo.ManuscriptLate.SpinComparison.Symplectic
