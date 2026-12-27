import PhaseTwo.ACWord

/-!
# The conjugated folded root word

Words operate on a column from right to left. Every individual letter
has order dividing two, so reversing a word gives its inverse.
-/
namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {R U : Type} [CommRing R] [CommRing U]

def nShort (R : Type) [CommRing R] : Word R := [(.sm,1),(.sp,1),(.sm,1)]

def nLong (R : Type) [CommRing R] : Word R := [(.lm,1),(.lp,1),(.lm,1)]

def rootShort (t : R) : Word R :=
  nShort R ++ nLong R ++ [(.sp,t)] ++ nLong R ++ nShort R

def root13 (v : R) : Word R := nShort R ++ [(.lp,v)] ++ nShort R

def root12 (u : R) : Word R := nLong R ++ root13 u ++ nLong R

def rootNeg12 (u : R) : Word R :=
  nLong R ++ nShort R ++ [(.lm,u)] ++ nShort R ++ nLong R

def unipotentWord (t u v : R) : Word R := rootShort t ++ root12 u ++ root13 v

def twistingWord (b α β : R) : Word R :=
  rootNeg12 (b*α) ++ [(.sm,α)] ++ nLong R ++ [(.sm,β)] ++ nLong R

def folded (_a b α β t u v : R) : Word R :=
  twistingWord b α β ++ unipotentWord t u v ++ (twistingWord b α β).reverse

def shearWord (a b α β P Q Y Z : R) : Word R :=
  folded a b α β (Z+α*β*P+β*Q+α*Y) (Q+α*P) (Y+β*P)

theorem map_folded (e : R →+* U) (a b α β t u v : R) :
    mapWord e (folded a b α β t u v) = folded (e a) (e b) (e α) (e β) (e t) (e u) (e v) := by
  simp only [mapWord,folded,unipotentWord,twistingWord,rootNeg12,root12,root13,rootShort,
    nLong,nShort,List.map_append,List.map_reverse,List.map_cons,List.map_nil,map_one,map_mul]

theorem map_shearWord (e : R →+* U) (a b α β P Q Y Z : R) :
    mapWord e (shearWord a b α β P Q Y Z) =
      shearWord (e a) (e b) (e α) (e β) (e P) (e Q) (e Y) (e Z) := by
  simp only [shearWord,map_folded,map_add,map_mul]

end
end CharTwo.PhaseTwo.AC
