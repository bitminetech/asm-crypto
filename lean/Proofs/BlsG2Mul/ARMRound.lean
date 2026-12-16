import Proofs.BlsG2Mul.ARMChooseStep
import Proofs.BlsG2Mul.ARMInitTrace

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5400000

namespace Crypto.BlsG2Mul.ARM64
open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.BlsG2Add.ARM64 (keepPlatform)
open EthLib.Cryptography.Bls (G1 G2)

variable {base : Word} {c : Invocation base} {s t : State} {q : G2} {ev : Trace}

def loopPC (base : Word) (n : Nat) : Word := if n = 0 then base+396#64 else base+176#64

structure LoopState (c : Invocation base) (s : State) (n : Nat) (q : G2) extends Active c s where
  pc : s.pc = loopPC base n
  count : s.readReg64 .x21 = BitVec.ofNat 64 n - 1#64
  acc : Holds s.mem (work c.cpu) q

def traceRound (b : State) (e : Trace) (d : State) (f : Trace) :=
  (((e ++ decodedEvents InitSite.round.code b) ++ chosenEvents (InitSite.round.done b)) ++ f) ++
    decodedEvents mulLatch d

structure RoundPath (c : Invocation base) (s t : State) (i : Fin 256) (q : G2) (ev : Trace) : Prop where
  path : LinkedExecution base s ev t
  platform : Platform s t
  exit : LoopState c t i.val (round (inputScalar c.cpu) i.val (inputPoint c.cpu) q)
  parts : ∃ b d e f, DoubleStep c s b q e ∧ InitStep c .round b ∧
    Choice c (InitSite.round.done b) i ∧
    AddStep c .add (chosen (InitSite.round.done b)) d q.double (pick c.cpu i) f ∧
    ev = traceRound b e d f

theorem latch_platform (s : State) : Platform s (afterMulLatch s) :=
  decoded_register_frame keepPlatform mulLatch s (by decide +kernel)

attribute [local irreducible] chosen InitSite.done afterMulLatch

theorem round_path (i : Fin 256) (entry : LoopState c s (i.val+1) q) :
    ∃ t ev, RoundPath c s t i q ev := by
  have count : s.readReg64 .x21 = BitVec.ofNat 64 i.val := by
    rw [entry.count,BitVec.ofNat_add,BitVec.add_sub_cancel]
  have pc : s.pc = base+176#64 := entry.pc
  obtain ⟨b,e,dbl⟩ := entry.toActive.double pc entry.acc
  let m := InitSite.round.done b
  have z := dbl.active.initialize .round dbl.pc
  have idx : m.readReg64 .x21 = BitVec.ofNat 64 i.val :=
    z.counter.trans (dbl.counter.trans count)
  have choice := z.active.choose i z.pc idx z.value
  have val : Holds (chosen m).mem (output c.cpu) q.double := by
    refine dbl.value.preserve (n := (chosen m).mem) c.outputValid ?_
    intro p hit
    have away : ¬(Slot.selected.region c.cpu).Contains p :=
      fun h => c.stackOutput p ⟨c.selected_inside p h,hit⟩
    exact (choice.frame p away).trans (z.frame p away)
  obtain ⟨d,f,add⟩ := choice.active.add .add (by decide) choice.pc val choice.value
  have dp : d.pc = base+388#64 := add.pc
  have di := add.counter.trans choice.counter
  have latch := outerLatch_replay i dp (add.active.images .wrapper) add.active.live di
  have l := mulLatch_effect d i di
  have next : Active c (afterMulLatch d) :=
    ⟨add.active.toCurrent.advance latch (fun p _ => by rw [l.mem]),l.sp.trans add.active.sp,
      l.result.trans add.active.res,l.point.trans add.active.src,l.scalar.trans add.active.key,
      l.status.trans add.active.live,fun p hit => by rw [l.mem]; exact add.active.slots p hit⟩
  have frame := z.platform.trans (choose_platform m)
  have keep := ((dbl.platform.trans frame).trans add.platform).trans
    (show Platform d (afterMulLatch d) from latch_platform d)
  refine ⟨afterMulLatch d,traceRound b e d f,⟨(((dbl.run.append z.run).append choice.run).append add.run).append latch,
    keep,⟨next,?_,l.counter.trans (congrArg (·-1#64) di),?_⟩,b,d,e,f,dbl,z,choice,add,rfl⟩⟩
  · rw [l.pc,dp,loopPC]
    by_cases h : i.val = 0
    · simp [h,BitVec.add_assoc]
    · rw [if_pos (by omega : 0 < i.val),if_neg h]
      bv_omega
  · rw [l.mem]
    exact add.value

#print axioms round_path
end Crypto.BlsG2Mul.ARM64
