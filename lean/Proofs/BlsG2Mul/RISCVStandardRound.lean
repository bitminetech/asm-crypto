import Proofs.BlsG2Mul.RISCVStandardChoice
import Proofs.BlsG2Mul.RISCVStandardLatch

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5400000

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305 (Word)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open EthLib.Cryptography.Bls (G1 G2)

variable {base : Word} {c : Invocation base} {s t : CPU} {q : G2} {ev : Trace}

def loopPC (base : Word) (n : Nat) : Word := if n = 0 then base+220#64 else base+100#64

structure LoopState (c : Invocation base) (s : CPU) (n : Nat) (q : G2) extends Active c s where
  pc : s.pc = loopPC c.cpu.pc n
  count : s.reg 19 = BitVec.ofNat 64 n - 1#64
  acc : Holds s.mem (work c.cpu) q

def traceRound (b : CPU) (e : Trace) (d : CPU) (f : Trace) :=
  (((e ++ copyEvents b) ++ chosenEvents (copiedInfinity b)) ++ f) ++ observations latch d

structure RoundPath (c : Invocation base) (s t : CPU) (i : Fin 256) (q : G2) (ev : Trace) : Prop where
  path : Replay (linkedAt c.cpu) s ev t
  exit : LoopState c t i.val (round (inputScalar c.cpu) i.val (inputPoint c.cpu) q)
  parts : ∃ b d e f, DoubleStep c s b q e ∧ Active c (copiedInfinity b) ∧
    (copiedInfinity b).pc = c.cpu.pc + 136#64 ∧ (copiedInfinity b).reg 19 = b.reg 19 ∧
    Choice c (copiedInfinity b) i ∧
    AddStep c .add (chosen (copiedInfinity b)) d q.double (pick c.cpu i) f ∧
    ev = traceRound b e d f

attribute [local irreducible] chosen copiedInfinity execute

theorem round_path (i : Fin 256) (entry : LoopState c s (i.val+1) q) :
    ∃ t ev, RoundPath c s t i q ev := by
  have count : s.reg 19 = BitVec.ofNat 64 i.val := by
    rw [entry.count,BitVec.ofNat_add,BitVec.add_sub_cancel]
  have pc : s.pc = c.cpu.pc+100#64 := entry.pc
  obtain ⟨b,e,dbl⟩ := entry.toActive.double pc entry.acc
  let m := copiedInfinity b
  obtain ⟨zrun,active,zpc,zidx,zero,zframe⟩ := dbl.active.copyPoint dbl.pc
  have idx : m.reg 19 = BitVec.ofNat 64 i.val :=
    zidx.trans (dbl.counter.trans count)
  have choice := active.choose i zpc idx zero
  have val : Holds (chosen m).mem (output c.cpu) q.double := by
    refine dbl.value.preserve (n := (chosen m).mem) c.outputValid ?_
    intro p hit
    have away : ¬(Slot.selected.region c.cpu).Contains p :=
      fun h => c.stackOutput p ⟨c.selected_inside p h,hit⟩
    exact (choice.frame p away).trans (zframe p away)
  obtain ⟨d,f,add⟩ := choice.active.add .add (by decide) choice.pc val choice.value
  have dp : d.pc = c.cpu.pc+214#64 := add.pc
  have di := add.counter.trans choice.counter
  have step := embed_main (latch_replay _ _ add.active.placed.main_code add.active.placed.grants dp)
  obtain ⟨ip,ic,memory,keep⟩ := latch_effect d i di
  have next := add.active.simple step memory keep
  refine ⟨execute latch d,traceRound b e d f,⟨(((dbl.run.append zrun).append choice.run).append add.run).append step,
    ⟨next,?_,ic.trans (congrArg (·-1#64) di),?_⟩,b,d,e,f,dbl,active,zpc,zidx,choice,add,rfl⟩⟩
  · rw [ip,dp,loopPC]
    by_cases h : i.val = 0
    · simp [h,BitVec.add_assoc]
    · rw [if_pos (by omega : 0 < i.val),if_neg h]
      bv_omega
  · rw [memory]
    exact add.value

#print axioms round_path
end Crypto.BlsG2Mul.Standard.RISCV64
