import Proofs.BlsFastVerify.ARMWordReplay
import Proofs.BlsFastVerify.ARMSaved

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsFastVerify.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

structure EntryRegs (l : Layout) (msg : Input l.hash l.msg) (base : Address) (s : State) : Prop where
  pc : s.pc = base
  key : s.readReg64 .x0 = l.keys.base
  message : s.readReg64 .x1 = msg.region.base
  signature : s.readReg64 .x2 = l.signature
  work : s.readReg64 .x3 = l.work.base
  output : s.readReg64 .x4 = l.valid
  live : s.status = .Running

structure Active (l : Layout) (msg : Input l.hash l.msg) (k : Stack) (s : State) : Prop where
  stack : s.sp = k.body
  key : s.readReg64 .x19 = l.keys.base
  message : s.readReg64 .x20 = msg.region.base
  signature : s.readReg64 .x21 = l.signature
  work : s.readReg64 .x22 = l.work.base
  output : s.readReg64 .x23 = l.valid
  live : s.status = .Running

theorem EntryRegs.enter (h : EntryRegs l msg base a) (e : CaptureFacts a (start a)) :
    Active l msg (stack a) (start a) ∧ (start a).pc = base + 52#64 := by
  refine ⟨⟨e.stack,e.savedKey.trans h.key,e.savedMsg.trans h.message,e.signature.trans h.signature,
    e.work.trans h.work,e.output.trans h.output,e.live.trans h.live⟩,?_⟩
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
  · exact ⟨h.stack,h.key,h.message,h.signature,h.work,h.output,h.live⟩
  · simp [updated,writeOffset,writeNext,pos,BitVec.add_assoc]
  · change s.mem.write64 (writeDest s) (writtenValue) = _
    rw [h.dest]
    rfl

#print axioms EntryRegs.enter
#print axioms Active.dest
#print axioms Active.write

end Crypto.BlsFastVerify.ARM64.Stages
