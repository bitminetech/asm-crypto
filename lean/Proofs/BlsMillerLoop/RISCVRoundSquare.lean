import Proofs.BlsMillerLoop.RISCVSquareComplete

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loopObservations observations DataGrants)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.RISCV64 (Branch reg_zero)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Addr)
open EthLib.Cryptography.Bls (Fp12)
variable {start : CPU} {s t : Crypto.RISCV64.CPU} {es : Trace} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}


theorem Gate.frame (g : Gate start.pc i s t) (b : Buffers) (k : Stack) :
    Impact b k (memory s) (memory t) := by
  unfold memory
  rw [g.mem]
  exact Impact.refl _ _ _


theorem Gate.value (g : Gate start.pc i s t) (h : Holds b (memory s) v) :
    Holds b (memory t) v := by
  unfold memory
  rw [g.mem]
  exact h

theorem round_square {other : CPU} (a : Active start b k s) (d : Active other b k t) (same : start.pc = other.pc)
    (g : Calls start b k s) (j : Calls other b k t)
    (h : FieldData start b k m s) (l : FieldData other b k n t)
    (pa : Pointers b s) (pd : Pointers b t)
    (pos : s.pc = start.pc + 200#64) (pos' : t.pc = other.pc + 200#64)
    (idx : Index i s) (idx' : Index i t) (hi : i ≤ 62)
    (hs : Holds b (memory s) v) (ht : Holds b (memory t) v) :
    ∃ u w, ∃ es : Trace, es.length ≤ 2 + squareCost ∧
      Path start s es u ∧ Path other t es w ∧
      Active start b k u ∧ Active other b k w ∧
      Carried s u ∧ Carried t w ∧
      Impact b k (memory s) (memory u) ∧ Impact b k (memory t) (memory w) ∧
      u.pc = start.pc + 242#64 ∧ w.pc = other.pc + 242#64 ∧
      Holds b (memory u) (if i = 62 then v else square v) ∧
      Holds b (memory w) (if i = 62 then v else square v) := by
  obtain ⟨p,q,x,y,au,aw⟩ := a.gate_pair d pos pos' same idx idx' hi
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
      square_complete au aw same (g.after p) (j.after q)
        (h.after p fx.outside) (l.after q fy.outside)
        (x.kept.pointers pa) (y.kept.pointers pd) pc pc' leftVal rightVal
    refine ⟨u,w,_,?_,p.append r1,q.append r2,f1,f2,x.kept.trans k1,y.kept.trans k2,
      fx.trans i1,fy.trans i2,z1,z2,v1,v2⟩
    rw [List.length_append,gate_length]
    exact Nat.add_le_add_left limit _

#print axioms Gate.frame
#print axioms Gate.value
#print axioms round_square

end Crypto.BlsMillerLoop.RISCV64
