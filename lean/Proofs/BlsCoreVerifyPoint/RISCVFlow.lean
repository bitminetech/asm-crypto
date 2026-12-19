import Proofs.BlsCoreVerifyPoint.RISCVCopyReplay
import Proofs.BlsCoreVerifyPoint.Decisions

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

def stack (s : CPU) : Stack := ⟨s.reg 2#5,128,0,3952⟩
def memory (s : CPU) : Arm64.Memory := s.mem
def start (s : CPU) := execute entryCode s

structure EntryRegs (l : Layout) (msg : Input l.hash l.msg) (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base
  key : s.reg 10#5 = l.point
  message : s.reg 11#5 = msg.region.base
  signature : s.reg 12#5 = l.signature
  work : s.reg 13#5 = l.work.base
  output : s.reg 14#5 = l.valid

structure Active (l : Layout) (msg : Input l.hash l.msg) (k : Stack) (s : CPU) : Prop where
  stack : s.reg 2#5 = k.body
  key : s.reg 9#5 = l.point
  message : s.reg 18#5 = msg.region.base
  signature : s.reg 19#5 = l.signature
  work : s.reg 20#5 = l.work.base
  output : s.reg 21#5 = l.valid

theorem EntryRegs.enter (h : EntryRegs l msg base a) (e : Captured a (start a)) :
    Active l msg (stack a) (start a) ∧ (start a).pc = base + 38#64 := by
  refine ⟨⟨e.stack,e.savedKey.trans h.key,e.savedMsg.trans h.message,e.signature.trans h.signature,
    e.work.trans h.work,e.output.trans h.output⟩,?_⟩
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
  · cases header <;> constructor <;>
      simp (config := {decide := true}) [updated,CPU.reg,CPU.put] <;>
      first | exact h.stack | exact h.key | exact h.message | exact h.signature | exact h.work | exact h.output
  · cases header <;> simp [updated,writeOffset,writeNext,pos,BitVec.add_assoc]
  · change s.mem.write64 (writeDest header s) (writtenValue header) = _
    rw [h.dest]
    rfl

theorem Active.setup (h : Active l msg k s) {c : Chunk} (e : Started base c s t) :
    Active l msg k t :=
  ⟨e.stack.trans h.stack,e.key.trans h.key,e.msg.trans h.message,e.sig.trans h.signature,
    e.work.trans h.work,e.valid.trans h.output⟩

theorem Active.copy (h : Active l msg k s) {c : Chunk} (e : Copied c s t)
    (pos : s.pc = base + BitVec.ofNat 64 c.body) :
    Active l msg k t ∧ t.pc = base + BitVec.ofNat 64 c.finish := by
  refine ⟨⟨e.stack.trans h.stack,e.key.trans h.key,e.msg.trans h.message,e.sig.trans h.signature,
    e.work.trans h.work,e.valid.trans h.output⟩,?_⟩
  rw [e.pc,pos,BitVec.add_assoc,← BitVec.ofNat_add,show c.body + (c.finish - c.body) = c.finish by cases c <;> rfl]

#print axioms EntryRegs.enter
#print axioms Active.dest
#print axioms Active.write
#print axioms Active.setup
#print axioms Active.copy

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
