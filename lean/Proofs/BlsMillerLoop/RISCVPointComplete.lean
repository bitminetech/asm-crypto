import Proofs.BlsMillerLoop.RISCVBranch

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

def rowSweep (add : Bool) := if add then Sweep.addition else Sweep.double

theorem merge_limit (add : Bool) (s : CPU) : (mergeTrace add s).length ≤ 1 := by
  cases add
  · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem point_complete {other : CPU} (a : Active start b k s) (d : Active other b k t) (same : start.pc = other.pc)
    (g : Calls start b k s) (j : Calls other b k t)
    (h : PointData start b k m s) (l : PointData other b k n t)
    (pa : Pointers b s) (pd : Pointers b t)
    (ra : OnRow b left.length s) (rd : OnRow b left.length t)
    (pos : s.pc = start.pc + BitVec.ofNat 64 (rowSweep add).repeatAt)
    (pos' : t.pc = other.pc + BitVec.ofNat 64 (rowSweep add).repeatAt)
    (mode : Mode add s) (mode' : Mode add t)
    (hs : Walk b (memory s) add left (r::right) f) (ht : Walk b (memory t) add left (r::right) f) :
    ∃ u w, ∃ es : Trace, es.length ≤ pointCost add + 3 ∧
      Path start s es u ∧ Path other t es w ∧
      (Active start b k u ∧ Carried s u ∧ Impact b k (memory s) (memory u) ∧
        u.pc = start.pc + BitVec.ofNat 64 (lineSite add).beginAt ∧ Pending b (memory u) add left right r f) ∧
      (Active other b k w ∧ Carried t w ∧ Impact b k (memory t) (memory w) ∧
        w.pc = other.pc + BitVec.ofNat 64 (lineSite add).beginAt ∧ Pending b (memory w) add left right r f) := by

  have p : s.pc = start.pc + 248#64 := by rw [pos];cases add <;> rfl
  have q : t.pc = other.pc + 248#64 := by rw [pos'];cases add <;> rfl
  obtain ⟨front,a1,c1,m1,pos1,arg1⟩ := a.route ra p mode
  obtain ⟨front',a2,c2,m2,pos2,arg2⟩ := d.route rd q mode'
  have eq := route_public (s := s) (t := t) (by rw [p,q,same])
  rw [← eq] at front'
  have f1 : Preserves b k (memory s) (memory (routed s)) := by rw [m1];exact .refl _ _ _
  have f2 : Preserves b k (memory t) (memory (routed t)) := by rw [m2];exact .refl _ _ _
  obtain ⟨u,w,events,limit,r1,r2,⟨au,cu,iu,pu,hu⟩,aw,cw,iw,pw,hw⟩ :=
    point_call (add := add) (left := left) (right := right) (r := r) (f := f)
      a1 a2 same (g.after front) (j.after front') (h.after front f1) (l.after front' f2)
      (c1.pointers pa) (c2.pointers pd) (ra.keep c1) (rd.keep c2) pos1 pos2 arg1 arg2
      (by rw [m1];exact hs) (by rw [m2];exact ht)
  obtain ⟨tail,au',cu',mu,pu'⟩ := au.merge pu
  obtain ⟨tail',aw',cw',mw,pw'⟩ := aw.merge pw
  have eq' := merge_public (add := add) (s := u) (t := w) (by rw [pu,pw,same])
  rw [← eq'] at tail'
  refine ⟨_,_,_,?_,(front.append r1).append tail,(front'.append r2).append tail',
    ⟨au',(c1.trans cu).trans cu',?_,pu',?_⟩,aw',(c2.trans cw).trans cw',?_,pw',?_⟩
  · rw [List.length_append,List.length_append]
    have size : (observations routeOps s).length = 2 := rfl
    have := merge_limit add u
    omega
  · rw [mu,← m1];exact iu
  · rw [mu];exact hu
  · rw [mw,← m2];exact iw
  · rw [mw];exact hw

#print axioms merge_limit
#print axioms point_complete

end Crypto.BlsMillerLoop.RISCV64
