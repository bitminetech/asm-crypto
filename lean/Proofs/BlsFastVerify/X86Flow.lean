import Proofs.BlsFastVerify.X86WordReplay
import Proofs.BlsFastVerify.X86Saved

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastVerify.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsFastVerify.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

structure EntryRegs (l : Layout) (msg : Input l.hash l.msg) (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  key : s.regs.get .rdi = l.keys.base
  message : s.regs.get .rsi = msg.region.base
  signature : s.regs.get .rdx = l.signature
  work : s.regs.get .rcx = l.work.base
  output : s.regs.get .r8 = l.valid
  live : s.ms = none

structure Active (l : Layout) (msg : Input l.hash l.msg) (k : Stack) (s : Cpu) : Prop where
  stack : s.regs.get .rsp = k.body
  key : s.regs.get .rbx = l.keys.base
  message : s.regs.get .rbp = msg.region.base
  signature : s.regs.get .r12 = l.signature
  work : s.regs.get .r13 = l.work.base
  output : s.regs.get .r14 = l.valid
  live : s.ms = none

theorem EntryRegs.enter (h : EntryRegs l msg base a) (e : Captured a (start a)) :
    Active l msg (stack a) (start a) ∧ (start a).rip = base + 32#64 := by
  refine ⟨⟨e.stack,e.savedKey.trans h.key,e.savedMsg.trans h.message,e.signature.trans h.signature,
    e.work.trans h.work,e.output.trans h.output,e.live⟩,?_⟩
  rw [e.pc,h.pc]

theorem Active.dest (h : Active l msg k s) :
    writeDest s = l.valid := by
  rw [writeDest,h.output]

theorem Active.write (h : Active l msg k s)
    (pos : s.rip = base + BitVec.ofNat 64 (writeOffset)) :
    Active l msg k (updated s) ∧
    (updated s).rip = base + BitVec.ofNat 64 (writeNext) ∧
    memory (updated s) = (memory s).write64 (l.valid) (writtenValue) := by
  refine ⟨?_,?_,?_⟩
  · exact ⟨h.stack,h.key,h.message,h.signature,h.work,h.output,h.live⟩
  · simp [updated,writeOffset,writeNext,pos,BitVec.add_assoc]
  · change byteView (s.mem.writeSize .q (writeDest s) (writtenValue)) = _
    rw [Crypto.X86_64.byteView_write64,h.dest]
    rfl

#print axioms EntryRegs.enter
#print axioms Active.dest
#print axioms Active.write

end Crypto.BlsFastVerify.X86_64.Stages
