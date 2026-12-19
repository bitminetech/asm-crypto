import Proofs.KzgVerifyImpl.RISCVPadReplay
import Proofs.KzgVerifyImpl.Frame

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyImpl.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

def stack (s : CPU) : Stack := ⟨s.reg 2#5,112,0,3952⟩
def memory (s : CPU) : Arm64.Memory := s.mem
def start (s : CPU) := execute entryCode s

structure EntryRegs (l : Layout) (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base
  setup : s.reg 10#5 = l.setup
  area : s.reg 11#5 = l.area
  output : s.reg 12#5 = l.valid

structure Active (l : Layout) (k : Stack) (s : CPU) : Prop where
  stack : s.reg 2#5 = k.body
  setup : s.reg 9#5 = l.setup
  area : s.reg 18#5 = l.area
  output : s.reg 19#5 = l.valid
  pairs : s.reg 20#5 = l.pairs

theorem EntryRegs.enter (h : EntryRegs l base a) (e : Captured a (start a)) :
    Active l (stack a) (start a) ∧ (start a).pc = base + 38#64 := by
  refine ⟨⟨e.stack,e.savedSetup.trans h.setup,e.savedArea.trans h.area,e.output.trans h.output,
    e.pairs.trans (congrArg (· + 384#64) h.area)⟩,?_⟩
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
  · constructor <;>
      simp (config := {decide := true}) [updated,CPU.reg,CPU.put] <;>
      first | exact h.stack | exact h.setup | exact h.area | exact h.output | exact h.pairs
  · simp [updated,writeOffset,writeNext,pos,BitVec.add_assoc]
  · change s.mem.write64 (writeDest s) writtenValue = _
    rw [h.dest]
    rfl

theorem Active.prepare (h : Active l k s) {c : Chunk} (e : Started base c s t) :
    Active l k t :=
  ⟨e.stack.trans h.stack,e.key.trans h.setup,e.msg.trans h.area,e.sig.trans h.output,
    e.work.trans h.pairs⟩

theorem Active.copy (h : Active l k s) {c : Chunk} (e : Copied c s t)
    (pos : s.pc = base + BitVec.ofNat 64 c.body) :
    Active l k t ∧ t.pc = base + BitVec.ofNat 64 c.finish := by
  refine ⟨⟨e.stack.trans h.stack,e.key.trans h.setup,e.msg.trans h.area,e.sig.trans h.output,
    e.work.trans h.pairs⟩,?_⟩
  rw [e.pc,pos,BitVec.add_assoc,← BitVec.ofNat_add,show c.body + (c.finish - c.body) = c.finish by cases c <;> rfl]

#print axioms EntryRegs.enter
#print axioms Active.dest
#print axioms Active.write
#print axioms Active.prepare
#print axioms Active.copy

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
