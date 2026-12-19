import Proofs.BlsCoreVerifyPoint.X86CopyReplay
import Proofs.BlsCoreVerifyPoint.Decisions

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

def stack (s : Cpu) : Stack := ⟨s.regs.get .rsp,72,8,3688⟩
def memory (s : Cpu) : Arm64.Memory := byteView s.mem
def start (s : Cpu) := execute entryCode s

structure EntryRegs (l : Layout) (msg : Input l.hash l.msg) (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  key : s.regs.get .rdi = l.point
  message : s.regs.get .rsi = msg.region.base
  signature : s.regs.get .rdx = l.signature
  work : s.regs.get .rcx = l.work.base
  output : s.regs.get .r8 = l.valid
  live : s.ms = none

structure Active (l : Layout) (msg : Input l.hash l.msg) (k : Stack) (s : Cpu) : Prop where
  stack : s.regs.get .rsp = k.body
  key : s.regs.get .rbx = l.point
  message : s.regs.get .rbp = msg.region.base
  signature : s.regs.get .r12 = l.signature
  work : s.regs.get .r13 = l.work.base
  output : s.regs.get .r14 = l.valid
  live : s.ms = none

theorem EntryRegs.enter (h : EntryRegs l msg base a) (e : Captured a (start a)) :
    Active l msg (stack a) (start a) ∧ (start a).rip = base + 29#64 := by
  refine ⟨⟨e.stack,e.savedKey.trans h.key,e.savedMsg.trans h.message,e.signature.trans h.signature,
    e.work.trans h.work,e.output.trans h.output,e.live⟩,?_⟩
  rw [e.pc,h.pc]

theorem Active.dest (h : Active l msg k s) (header : Bool) :
    writeDest header s = if header then l.work.base else l.valid := by
  rw [writeDest,h.work,h.output]

theorem Active.write (h : Active l msg k s) (header : Bool)
    (pos : s.rip = base + BitVec.ofNat 64 (writeOffset header)) :
    Active l msg k (updated header s) ∧
    (updated header s).rip = base + BitVec.ofNat 64 (writeNext header) ∧
    memory (updated header s) = (memory s).write64 (if header then l.work.base else l.valid) (writtenValue header) := by
  refine ⟨?_,?_,?_⟩
  · cases header <;> exact ⟨h.stack,h.key,h.message,h.signature,h.work,h.output,h.live⟩
  · cases header <;> simp [updated,writeOffset,writeNext,pos,BitVec.add_assoc]
  · change byteView (s.mem.writeSize .q (writeDest header s) (writtenValue header)) = _
    rw [Crypto.X86_64.byteView_write64,h.dest]
    rfl

theorem Active.setup (h : Active l msg k s) {c : Chunk} (e : Started base c s t) :
    Active l msg k t :=
  ⟨e.stack.trans h.stack,e.key.trans h.key,e.msg.trans h.message,e.sig.trans h.signature,
    e.work.trans h.work,e.valid.trans h.output,e.live⟩

theorem Active.copy (h : Active l msg k s) {c : Chunk} (e : Copied c s t)
    (pos : s.rip = base + BitVec.ofNat 64 c.body) :
    Active l msg k t ∧ t.rip = base + BitVec.ofNat 64 c.finish := by
  refine ⟨⟨e.stack.trans h.stack,e.key.trans h.key,e.msg.trans h.message,e.sig.trans h.signature,
    e.work.trans h.work,e.valid.trans h.output,e.live⟩,?_⟩
  rw [e.pc,pos,BitVec.add_assoc,← BitVec.ofNat_add,show c.body + (c.finish - c.body) = c.finish by cases c <;> rfl]

#print axioms EntryRegs.enter
#print axioms Active.dest
#print axioms Active.write
#print axioms Active.setup
#print axioms Active.copy

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
