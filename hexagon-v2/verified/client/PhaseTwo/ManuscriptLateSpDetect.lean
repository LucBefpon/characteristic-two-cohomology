import PhaseTwo.ManuscriptLateSpHom

/-! # Theorem 12.6, faithfulness on torus points and on tangent vectors -/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data}
open CharTwo.PhaseTwo.AC
open CharTwo.Symbol CharTwo.Highest CharTwo.AstraSprint.Lines
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open Orthogonal (Slot Space Model vec mate e f)
variable {lam α : F.P} {p : d.RootGroups}
open Orthogonal
variable {M : Model G n}

namespace Chain
variable (c : Chain d n)

def Diagonal (M : Model G n) : Prop :=
  ∀ t i, M.op (F.T.τ t) (vec K (f i)) = (character (c.u i) t : K) • vec K (f i)

theorem diagonal_entry (e : c.Diagonal M) (h : G.separating) (i : Fin n) (t : TorusPoints K F.rank) :
    (F.T.τ t).eval ((hom M h).pull (entry K n (place (f i)) (place (f i)))) =
      (character (c.u i) t : K) := by
  rw [hom_entry,M.matrix,e t i]
  simp [vec]

theorem torus (e : c.Diagonal M) (h : G.separating) {x : G.Point K}
    (hx : x ∈ F.T.τ.range) (he : (hom M h).point x = 1) : x = 1 := by
  obtain ⟨t,rfl⟩ := hx
  let U : AddSubgroup F.P :=
    { carrier := {a | character a t = 1}
      zero_mem' := character_zero _
      add_mem' := fun {a b} ha hb => by
        change character a t = 1 at ha
        change character b t = 1 at hb
        change character (a+b) t = 1
        rw [character_add,ha,hb,one_mul]
      neg_mem' := fun {a} ha => by
        change character a t = 1 at ha
        change character (-a) t = 1
        rw [character_neg,ha,inv_one] }
  have hu (i : Fin n) : c.u i ∈ U.toIntSubmodule := by
    change character (c.u i) t = 1
    apply Units.ext
    rw [← c.diagonal_entry e h,← Hom.point_eval,he,Point.one_eval,entry_one,
      Matrix.one_apply_eq,Algebra.algebraMap_self_apply,Units.val_one]
  have ht : t = 1 := Lattice.character_separates_points fun a => by
    rw [character_one]
    exact c.generation hu a
  rw [ht,map_one]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
theorem faithful_tangent (red : G.Reductive) (e : c.Diagonal M) (h : G.separating) :
    Function.Injective (hom M h).tangent := by
  have hs : ChecksTorus d (hom M h).tangent.ker := by
    constructor
    · intro g v hv
      rw [LinearMap.mem_ker,← Hom.tangent_localAd red.smooth,LinearMap.mem_ker.mp hv]
      exact map_zero (localAdEquiv ((hom M h).point g))
    intro v hv ht
    apply F.T.dChar_detect ht
    let U : AddSubgroup F.P :=
      { carrier := {a | F.T.dChar a v = 0}
        zero_mem' := F.T.dChar_zero ht
        add_mem' := fun {a b} ha hb => (F.T.dChar_add ht a b).trans
          ((congrArg₂ (· + ·) ha hb).trans (zero_add _))
        neg_mem' := fun {a} ha => (F.T.dChar_neg ht a).trans
          ((congrArg Neg.neg ha).trans neg_zero) }
    have hu (i) : c.u i ∈ U.toIntSubmodule := by
      change F.T.dChar (c.u i) v = 0
      rw [F.T.dChar_eq ht _ (c.diagonal_entry e h i),← Hom.tangent_apply,LinearMap.mem_ker.mp hv]
      rfl
    exact c.generation hu
  exact LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun _ hv =>
    hs.zero red (Blocks.saturated c.coords.2) hv)

end Chain
end
end PhaseTwo.ManuscriptLate.Sp
