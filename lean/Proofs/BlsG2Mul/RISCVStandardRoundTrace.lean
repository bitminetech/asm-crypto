import Proofs.BlsG2Mul.RISCVStandardRound

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (observations)
open EthLib.Cryptography.Bls (G2)

variable {base : Addr} {c d : Invocation base} {s t u v : CPU} {q r : G2} {i : Fin 256} {e f : Trace}

def selectionSteps := bitArgs.length + 36 * selectRound.length
def copySteps := copyArgs.length + 36 * roundCopy.length
def roundSteps := (((doubleSteps + copySteps) + selectionSteps) + addSteps .add) + latch.length

theorem RoundPath.length (h : RoundPath c s t i q e) : e.length = roundSteps := by
  obtain ⟨_,_,_,_,dbl,_,_,_,_,add,rfl⟩ := h.parts
  simp only [traceRound,List.length_append,copyEvents,chosenEvents,observations_count,copy_count,select_count,
    dbl.length,add.length,roundSteps,selectionSteps,copySteps]

theorem Active.stack_eq (a : Active c s) (b : Active d u) (same : Same c.cpu d.cpu) : s.reg 2 = u.reg 2 :=
  a.sp.trans ((same.addr .acc).trans b.sp.symm)

theorem Same.inf (same : Same s t) : (infinityRegion s).base = (infinityRegion t).base := by
  simp only [infinityRegion,same.pc]

theorem LoopState.idx (a : LoopState c s (i.val+1) q) : s.reg 19 = BitVec.ofNat 64 i.val := by
  rw [a.count,BitVec.ofNat_add,BitVec.add_sub_cancel]

theorem RoundPath.events (a : RoundPath c s t i q e) (b : RoundPath d u v i r f)
    (same : Same c.cpu d.cpu) (ls : LoopState c s (i.val+1) q)
    (rs : LoopState d u (i.val+1) r) : e = f := by
  obtain ⟨w,x,_,_,ds,zs,ps,is',cs,as',rfl⟩ := a.parts
  obtain ⟨y,z,_,_,dt,zt,pt,it,ct,at',rfl⟩ := b.parts
  have de := ds.events dt same (by rw [ls.pc,rs.pc,same.pc])
  have ze : copyEvents w = copyEvents y :=
    copy_phase_public (by rw [ds.pc,dt.pc,same.pc]) (ds.active.stack_eq dt.active same)
      (ds.active.inf.trans (same.inf.trans dt.active.inf.symm))
  have si := is'.trans (ds.counter.trans (ls.idx (i := i)))
  have ti := it.trans (dt.counter.trans (rs.idx (i := i)))
  have ce : chosenEvents (copiedInfinity w) = chosenEvents (copiedInfinity y) :=
    chosen_trace_public (by rw [ps,pt,same.pc]) (zs.key.trans (same.key.trans zt.key.symm))
      (si.trans ti.symm) (zs.stack_eq zt same) (zs.src.trans (same.src.trans zt.src.symm)) i si ti
  have ae := as'.events at' same (by rw [cs.pc,ct.pc,same.pc])
  unfold traceRound
  rw [de,ze,ce,ae,latch_public x z (by rw [as'.pc,at'.pc,same.pc])]

#print axioms RoundPath.events
#print axioms RoundPath.length
end Crypto.BlsG2Mul.Standard.RISCV64
