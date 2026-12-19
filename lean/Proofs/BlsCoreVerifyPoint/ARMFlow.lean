import Proofs.BlsCoreVerifyPoint.ARMSetupReplay
import Proofs.BlsCoreVerifyPoint.Decisions

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

def stack (s : State) : Stack := ⟨s.sp,112,0,3856⟩
def memory (s : State) : Arm64.Memory := s.mem
def start (s : State) := captured s

structure EntryRegs (l : Layout) (msg : Input l.hash l.msg) (base : Address) (s : State) : Prop where
  pc : s.pc = base
  key : s.readReg64 .x0 = l.point
  message : s.readReg64 .x1 = msg.region.base
  signature : s.readReg64 .x2 = l.signature
  work : s.readReg64 .x3 = l.work.base
  output : s.readReg64 .x4 = l.valid
  live : s.status = .Running

structure Active (l : Layout) (msg : Input l.hash l.msg) (k : Stack) (s : State) : Prop where
  stack : s.sp = k.body
  key : s.readReg64 .x19 = l.point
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

theorem Active.dest (h : Active l msg k s) (header : Bool) :
    writeDest header s = if header then l.work.base else l.valid := by
  rw [writeDest,h.work,h.output]

theorem Active.write (h : Active l msg k s) (header : Bool)
    (pos : s.pc = base + BitVec.ofNat 64 (writeOffset header)) :
    Active l msg k (updated header s) ∧
    (updated header s).pc = base + BitVec.ofNat 64 (writeNext header) ∧
    memory (updated header s) = (memory s).write64 (if header then l.work.base else l.valid) (writtenValue header) := by
  refine ⟨?_,?_,?_⟩
  · cases header <;> exact ⟨h.stack,h.key,h.message,h.signature,h.work,h.output,h.live⟩
  · cases header <;> simp [updated,writeOffset,writeNext,pos,BitVec.add_assoc]
  · change s.mem.write64 (writeDest header s) (writtenValue header) = _
    rw [h.dest]
    rfl

theorem Active.setup (h : Active l msg k s) {c : Chunk} (e : Started base c s t) :
    Active l msg k t :=
  ⟨e.stack.trans h.stack,e.key.trans h.key,e.msg.trans h.message,e.sig.trans h.signature,
    e.work.trans h.work,e.valid.trans h.output,e.live.trans h.live⟩

theorem Active.copy (h : Active l msg k s) {c : Chunk} (e : Copied c s t)
    (pos : s.pc = base + BitVec.ofNat 64 c.body) :
    Active l msg k t ∧ t.pc = base + BitVec.ofNat 64 c.finish := by
  refine ⟨⟨e.stack.trans h.stack,e.key.trans h.key,e.msg.trans h.message,e.sig.trans h.signature,
    e.work.trans h.work,e.valid.trans h.output,e.live.trans h.live⟩,?_⟩
  rw [e.pc,pos,BitVec.add_assoc,← BitVec.ofNat_add,show c.body + (c.finish - c.body) = c.finish by cases c <;> rfl]

#print axioms EntryRegs.enter
#print axioms Active.dest
#print axioms Active.write
#print axioms Active.setup
#print axioms Active.copy

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
