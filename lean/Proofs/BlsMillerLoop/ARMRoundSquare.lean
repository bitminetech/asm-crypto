import Proofs.BlsMillerLoop.ARMSquareComplete

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (instructionObservation)
open Arm64 (ConditionHolds)
open Crypto.ARM64.Imported (InstructionObservation allPerm_true_iff)
open EthLib.Cryptography.Bls (Fp12)
variable {base : Word} {s t : Arm64.State} {es : List InstructionObservation} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}


theorem Gate.frame (g : Gate base i s t) (b : Buffers) (k : Stack) :
    Impact b k (memory s) (memory t) := by
  unfold memory
  rw [g.mem]
  exact Impact.refl _ _ _


theorem Gate.value (g : Gate base i s t) (h : Holds b (memory s) v) :
    Holds b (memory t) v := by
  unfold memory
  rw [g.mem]
  exact h

theorem round_square (a : Active base b k s) (d : Active base b k t)
    (g : Calls base b k s) (j : Calls base b k t)
    (h : FieldData base b k m s) (l : FieldData base b k n t)
    (pa : Pointers b s) (pd : Pointers b t)
    (pos : s.pc = base + 404#64) (pos' : t.pc = base + 404#64)
    (idx : Index i s) (idx' : Index i t) (hi : i ≤ 62)
    (hs : Holds b (memory s) v) (ht : Holds b (memory t) v) :
    ∃ u w, ∃ es : List InstructionObservation, es.length ≤ 2 + squareCost ∧
      Path base s es u ∧ Path base t es w ∧
      Active base b k u ∧ Active base b k w ∧
      Carried s u ∧ Carried t w ∧
      Impact b k (memory s) (memory u) ∧ Impact b k (memory t) (memory w) ∧
      u.pc = base + 448#64 ∧ w.pc = base + 448#64 ∧
      Holds b (memory u) (if i = 62 then v else square v) ∧
      Holds b (memory w) (if i = 62 then v else square v) := by
  obtain ⟨p,q,x,y,au,aw⟩ := a.gate_pair d pos pos' idx idx' hi
  have fx := x.frame b k
  have fy := y.frame b k
  have leftVal := x.value hs
  have rightVal := y.value ht
  have pc := x.pc
  have pc' := y.pc
  by_cases first : i = 62
  · rw [squareNext,if_pos first] at pc pc'
    rw [if_pos first]
    exact ⟨_,_,_,by rw [gate_length];exact Nat.le_add_right _ _,p,q,au,aw,x.kept,y.kept,
      fx,fy,pc,pc',leftVal,rightVal⟩
  · rw [squareNext,if_neg first] at pc pc'
    rw [if_neg first]
    obtain ⟨u,w,ev,limit,r1,r2,f1,f2,k1,k2,i1,i2,z1,z2,v1,v2⟩ :=
      square_complete au aw (g.after p) (j.after q)
        (h.after p fx.outside) (l.after q fy.outside)
        (x.kept.pointers pa) (y.kept.pointers pd) pc pc' leftVal rightVal
    refine ⟨u,w,_,?_,p.append r1,q.append r2,f1,f2,x.kept.trans k1,y.kept.trans k2,
      fx.trans i1,fy.trans i2,z1,z2,v1,v2⟩
    rw [List.length_append,gate_length]
    exact Nat.add_le_add_left limit _

#print axioms Gate.frame
#print axioms Gate.value
#print axioms round_square

end Crypto.BlsMillerLoop.ARM64
