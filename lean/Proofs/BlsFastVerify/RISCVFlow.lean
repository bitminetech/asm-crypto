import Proofs.BlsFastVerify.RISCVWordReplay
import Proofs.BlsFastVerify.RISCVSaved

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsFastVerify.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

structure EntryRegs (l : Layout) (msg : Input l.hash l.msg) (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base
  key : s.reg 10#5 = l.keys.base
  message : s.reg 11#5 = msg.region.base
  signature : s.reg 12#5 = l.signature
  work : s.reg 13#5 = l.work.base
  output : s.reg 14#5 = l.valid

structure Active (l : Layout) (msg : Input l.hash l.msg) (k : Stack) (s : CPU) : Prop where
  stack : s.reg 2#5 = k.body
  key : s.reg 9#5 = l.keys.base
  message : s.reg 18#5 = msg.region.base
  signature : s.reg 19#5 = l.signature
  work : s.reg 20#5 = l.work.base
  output : s.reg 21#5 = l.valid

theorem EntryRegs.enter (h : EntryRegs l msg base a) (e : Captured a (start a)) :
    Active l msg (stack a) (start a) ∧ (start a).pc = base + 38#64 := by
  refine ⟨⟨e.stack,e.savedKey.trans h.key,e.savedMsg.trans h.message,e.signature.trans h.signature,
    e.work.trans h.work,e.output.trans h.output⟩,?_⟩
  rw [e.pc,h.pc]

theorem Active.dest (h : Active l msg k s) :
    writeDest s = l.valid := by
  rw [writeDest,h.output]

theorem Active.write (h : Active l msg k s)
    (pos : s.pc = base + BitVec.ofNat 64 (writeOffset)) :
    Active l msg k (updated s) ∧
    (updated s).pc = base + BitVec.ofNat 64 (writeNext) ∧
    memory (updated s) = (memory s).write64 (l.valid) (writtenValue) := by
  refine ⟨?_,?_,?_⟩
  · constructor <;>
      simp (config := {decide := true}) [updated,CPU.reg] <;>
      first | exact h.stack | exact h.key | exact h.message | exact h.signature | exact h.work | exact h.output
  · simp [updated,writeOffset,writeNext,pos,BitVec.add_assoc]
  · change s.mem.write64 (writeDest s) (writtenValue) = _
    rw [h.dest]
    rfl

#print axioms EntryRegs.enter
#print axioms Active.dest
#print axioms Active.write

end Crypto.BlsFastVerify.RISCV64.Stages
