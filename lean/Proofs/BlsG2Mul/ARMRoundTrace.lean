import Proofs.BlsG2Mul.ARMRound
import Proofs.BlsG2Mul.ARMChildTrace

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 15000

namespace Crypto.BlsG2Mul.ARM64
open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open EthLib.Cryptography.Bls (G2)

attribute [local irreducible] chosen InitSite.done afterMulLatch
variable {base : Word} {c d : Invocation base} {s t u v : State} {e f : Trace}
  {q r : G2} {i : Fin 256}

theorem select_events_length (s : State) (n : Nat) :
    (Crypto.BlsG2Mul.ARM64.selectEvents s n).length =
      n * Crypto.BlsG2Mul.ARM64.selectRoundCode.length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Crypto.BlsG2Mul.ARM64.selectEvents, List.length_append,
      Crypto.HMACSHA256.ARM64.decodedEvents_length, ih, Nat.succ_mul]

def selectionSteps : Nat :=
  Crypto.BlsG2Mul.ARM64.examineBit.length + Crypto.BlsG2Mul.ARM64.setupCode.length +
    36 * Crypto.BlsG2Mul.ARM64.selectRoundCode.length

theorem chosen_events_length (s : State) : (chosenEvents s).length = selectionSteps := by
  simp only [chosenEvents,selectionSteps,List.length_append,decodedEvents_length,select_events_length]

def roundSteps := (((doubleSteps + InitSite.round.code.length) + selectionSteps) + addSteps .add) + mulLatch.length

theorem RoundPath.length (h : RoundPath c s t i q e) : e.length = roundSteps := by
  obtain ⟨_,_,_,_,dbl,_,_,add,rfl⟩ := h.parts
  simp only [traceRound,List.length_append,decodedEvents_length,chosen_events_length,dbl.length,add.length,roundSteps]

theorem Active.stack_eq (a : Active c s) (b : Active d u) (same : Same c.cpu d.cpu) : s.sp = u.sp :=
  a.sp.trans ((same.addr .acc).trans b.sp.symm)

theorem LoopState.idx (a : LoopState c s (i.val+1) q) : s.readReg64 .x21 = BitVec.ofNat 64 i.val := by
  rw [a.count,BitVec.ofNat_add,BitVec.add_sub_cancel]

theorem RoundPath.events (a : RoundPath c s t i q e) (b : RoundPath d u v i r f)
    (same : Same c.cpu d.cpu) (ls : LoopState c s (i.val+1) q)
    (rs : LoopState d u (i.val+1) r) : e = f := by
  obtain ⟨w,x,_,_,ds,zs,cs,as',rfl⟩ := a.parts
  obtain ⟨y,z,_,_,dt,zt,ct,at',rfl⟩ := b.parts
  have de := ds.events dt same (ls.pc.trans rs.pc.symm) (ls.stack_eq rs.toActive same)
  have ze := InitSite.round.events_public (ds.pc.trans dt.pc.symm) (ds.active.stack_eq dt.active same)
    zs.grants zt.grants
  have si := zs.counter.trans (ds.counter.trans (ls.idx (i := i)))
  have ti := zt.counter.trans (dt.counter.trans (rs.idx (i := i)))
  obtain ⟨readS,accessS,_⟩ := zs.active.access i
  obtain ⟨readT,accessT,_⟩ := zt.active.access i
  have ce := chosen_public i readS readT accessS accessT (zs.pc.trans zt.pc.symm)
    (zs.active.stack_eq zt.active same) (zs.active.key.trans (same.key.trans zt.active.key.symm))
    (zs.active.src.trans (same.src.trans zt.active.src.symm)) si ti zs.active.live zt.active.live
  have ae := as'.events at' same (cs.pc.trans ct.pc.symm) (cs.active.stack_eq ct.active same)
  unfold traceRound
  rw [de,ze,ce,ae,outerLatch_observes x i (as'.counter.trans cs.counter),
    outerLatch_observes z i (at'.counter.trans ct.counter),as'.pc,at'.pc,
    as'.active.stack_eq at'.active same]

#print axioms RoundPath.events
#print axioms RoundPath.length
end Crypto.BlsG2Mul.ARM64
