import Proofs.BlsHashToG2.RISCVRestore
import Proofs.BlsHashToG2.Publish

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.RISCV64.Stages

open Crypto.Baseline (Address)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsXmd.ARM64 (Same)

open Crypto.RISCV64 (CPU)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {a s t : CPU} {fast : Bool}

abbrev Output (l : Layout) (a s : CPU) :=
  Answer l (a.reg 2) 3392 a.mem s.mem (s.reg 10#5)

structure Outcome (l : Layout) (a s : CPU) : Prop where
  answer : Output l a s
  abi : BlsXmd.RISCV64.ABI a s
  returned : s.pc = a.reg 1

theorem Exit.outcome (h : Exit a s) (answer : Output l a s)
    (aligned : a.reg 1 &&& ~~~(1#64) = a.reg 1) : Outcome l a (returned s) := by
  obtain ⟨value,_,memory⟩ := returned_effect s
  refine ⟨?_,h.abi,h.returned_pc aligned⟩
  unfold Output
  rw [memory,value]
  exact answer

def shortExit (s : CPU) := ((afterGate s).advance 2).put 10#5 1#64

theorem Inputs.short (p : Inputs l msg dst a) (x : Captured a s) (small : ¬l.fits) :
    Exit a (shortExit s) ∧ Output l a (shortExit s) := by
  have f := saved_frame p.room x
  have same : s.mem = spills a := x.memory
  refine ⟨⟨p.room.smaller (by decide : 112 ≤ 3392),?_,?_,?_,?_⟩,?_⟩
  · simpa (config := {decide := true}) [shortExit,afterGate,Crypto.RISCV64.reg_put,
      Crypto.RISCV64.reg_advance,CPU.reg,CPU.put,CPU.advance] using x.stack
  · rw [← same]
    exact fun _ _ => rfl
  · simpa (config := {decide := true}) [shortExit,afterGate,Crypto.RISCV64.reg_put,
      Crypto.RISCV64.reg_advance,CPU.reg,CPU.put,CPU.advance] using x.gp
  · simpa (config := {decide := true}) [shortExit,afterGate,Crypto.RISCV64.reg_put,
      Crypto.RISCV64.reg_advance,CPU.reg,CPU.put,CPU.advance] using x.tp
  · unfold Output shortExit
    rw [Crypto.RISCV64.reg_put]
    exact Answer.insufficient p.room small f

#print axioms Exit.outcome
#print axioms Inputs.short

end Crypto.BlsHashToG2.RISCV64.Stages
