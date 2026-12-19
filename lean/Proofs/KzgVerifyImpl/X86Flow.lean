import Proofs.KzgVerifyImpl.X86PadReplay
import Proofs.KzgVerifyImpl.X86CopyReplay
import Proofs.KzgVerifyImpl.Frame

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyImpl.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

def stack (s : Cpu) : Stack := ⟨s.regs.get .rsp,56,8,3688⟩
def memory (s : Cpu) : Arm64.Memory := byteView s.mem
def start (s : Cpu) := execute entryCode s

structure EntryRegs (l : Layout) (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  setup : s.regs.get .rdi = l.setup
  area : s.regs.get .rsi = l.area
  output : s.regs.get .rdx = l.valid
  live : s.ms = none

structure Active (l : Layout) (k : Stack) (s : Cpu) : Prop where
  stack : s.regs.get .rsp = k.body
  setup : s.regs.get .rbx = l.setup
  area : s.regs.get .rbp = l.area
  output : s.regs.get .r12 = l.valid
  pairs : s.regs.get .r13 = l.pairs
  live : s.ms = none

theorem EntryRegs.enter (h : EntryRegs l base a) (e : Captured a (start a)) :
    Active l (stack a) (start a) ∧ (start a).rip = base + 30#64 := by
  refine ⟨⟨e.stack,e.savedSetup.trans h.setup,e.savedArea.trans h.area,e.output.trans h.output,
    e.pairs.trans (congrArg (· + 384#64) h.area),e.live⟩,?_⟩
  rw [e.pc,h.pc]

theorem Active.dest (h : Active l k s) :
    writeDest s = l.pairs := by
  exact h.pairs

theorem Active.write (h : Active l k s)
    (pos : s.rip = base + BitVec.ofNat 64 writeOffset) :
    Active l k (updated s) ∧
    (updated s).rip = base + BitVec.ofNat 64 writeNext ∧
    memory (updated s) = (memory s).write64 (l.pairs) writtenValue := by
  refine ⟨?_,?_,?_⟩
  · exact ⟨h.stack,h.setup,h.area,h.output,h.pairs,h.live⟩
  · simp [updated,writeOffset,writeNext,pos,BitVec.add_assoc]
  · change byteView (s.mem.writeSize .q (writeDest s) writtenValue) = _
    rw [Crypto.X86_64.byteView_write64,h.dest]
    rfl

theorem Active.prepare (h : Active l k s) {c : Chunk} (e : Started base c s t) :
    Active l k t :=
  ⟨e.stack.trans h.stack,e.key.trans h.setup,e.msg.trans h.area,e.sig.trans h.output,
    e.work.trans h.pairs,e.live⟩

theorem Active.copy (h : Active l k s) {c : Chunk} (e : Copied c s t)
    (pos : s.rip = base + BitVec.ofNat 64 c.body) :
    Active l k t ∧ t.rip = base + BitVec.ofNat 64 c.finish := by
  refine ⟨⟨e.stack.trans h.stack,e.key.trans h.setup,e.msg.trans h.area,e.sig.trans h.output,
    e.work.trans h.pairs,e.live⟩,?_⟩
  rw [e.pc,pos,BitVec.add_assoc,← BitVec.ofNat_add,show c.body + (c.finish - c.body) = c.finish by cases c <;> rfl]

#print axioms EntryRegs.enter
#print axioms Active.dest
#print axioms Active.write
#print axioms Active.prepare
#print axioms Active.copy

end Crypto.Kzg.VerifyImpl.X86_64.Stages
