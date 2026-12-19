import Proofs.KzgVerifyImpl.ARMPadReplay
import Proofs.KzgVerifyImpl.Frame

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyImpl.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {a s t : State} {base : Address} {k : Stack}

def stack (s : State) : Stack := ⟨s.sp,96,0,3856⟩
def memory (s : State) : Arm64.Memory := s.mem
def start (s : State) := captured s

structure EntryRegs (l : Layout) (base : Address) (s : State) : Prop where
  pc : s.pc = base
  setup : s.readReg64 .x0 = l.setup
  area : s.readReg64 .x1 = l.area
  output : s.readReg64 .x2 = l.valid
  live : s.status = .Running

structure Active (l : Layout) (k : Stack) (s : State) : Prop where
  stack : s.sp = k.body
  setup : s.readReg64 .x19 = l.setup
  area : s.readReg64 .x20 = l.area
  output : s.readReg64 .x21 = l.valid
  pairs : s.readReg64 .x22 = l.pairs
  live : s.status = .Running

theorem EntryRegs.enter (h : EntryRegs l base a) (e : CaptureFacts a (start a)) :
    Active l (stack a) (start a) ∧ (start a).pc = base + 44#64 := by
  refine ⟨⟨e.stack,e.savedSetup.trans h.setup,e.savedArea.trans h.area,e.output.trans h.output,
    e.pairs.trans (congrArg (· + 384#64) h.area),e.live.trans h.live⟩,?_⟩
  rw [e.pc,h.pc]

theorem Active.dest (h : Active l k s) :
    writeDest s = l.pairs := by
  exact h.pairs

theorem Active.write (h : Active l k s)
    (pos : s.pc = base + BitVec.ofNat 64 writeOffset) :
    Active l k (updated s) ∧
    (updated s).pc = base + BitVec.ofNat 64 writeNext ∧
    memory (updated s) = (memory s).write64 (l.pairs) writtenValue := by
  refine ⟨?_,?_,?_⟩
  · exact ⟨h.stack,h.setup,h.area,h.output,h.pairs,h.live⟩
  · simp [updated,writeOffset,writeNext,pos,BitVec.add_assoc]
  · change s.mem.write64 (writeDest s) writtenValue = _
    rw [h.dest]
    rfl

theorem Active.prepare (h : Active l k s) {c : Chunk} (e : Started base c s t) :
    Active l k t :=
  ⟨e.stack.trans h.stack,e.key.trans h.setup,e.msg.trans h.area,e.sig.trans h.output,
    e.work.trans h.pairs,e.live.trans h.live⟩

theorem Active.copy (h : Active l k s) {c : Chunk} (e : Copied c s t)
    (pos : s.pc = base + BitVec.ofNat 64 c.body) :
    Active l k t ∧ t.pc = base + BitVec.ofNat 64 c.finish := by
  refine ⟨⟨e.stack.trans h.stack,e.key.trans h.setup,e.msg.trans h.area,e.sig.trans h.output,
    e.work.trans h.pairs,e.live.trans h.live⟩,?_⟩
  rw [e.pc,pos,BitVec.add_assoc,← BitVec.ofNat_add,show c.body + (c.finish - c.body) = c.finish by cases c <;> rfl]

#print axioms EntryRegs.enter
#print axioms Active.dest
#print axioms Active.write
#print axioms Active.prepare
#print axioms Active.copy

end Crypto.Kzg.VerifyImpl.ARM64.Stages
