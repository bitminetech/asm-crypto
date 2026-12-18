import Proofs.BlsAggregate.ARMParserImage
import Proofs.BlsAggregate.ARMAdditionImage
import Proofs.BlsAggregate.ARMCompressionImage
import Proofs.BlsAggregate.ARMSerial

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsFp12Mul.ARM64 (view)

/-- Static entry facts only. Callee invocation witnesses are derived after launch. -/
structure Entry (o : State) : Prop extends Access o where
  linkAligned : (o.readReg64 .lr).toNat % 4 = 0
  parser : ParserImage (parseBase o.pc) o
  addition : AdditionImage (addBase o.pc) o
  compression : CompressionImage (compressBase o.pc) o

theorem Entry.resources {o : State} (h : Entry o) : Resources o where
  placed := h.placed
  code := h.code
  aligned := by have := h.addition.alignedBase; omega
  parse := fun r lt p => h.toAccess.parse h.parser r lt p
  add := fun r p => h.toAccess.add h.addition r p
  compress := fun r p => h.toAccess.encoding h.compression r p
  live := h.live
  stackAligned := h.aligned
  readStack := h.stackRead
  writeStack := h.stackWrite
  linkAligned := h.linkAligned
  inputRead := h.inputRead
  outputWrite := h.outputWrite
  poolRead := h.poolRead
  one := h.one

def scopeAt (base : Address) (s : State) : BorrowScope where
  shared p := (⟨base,308⟩ : Region).Contains p ∨ (header s).region.Contains p ∨
    (oneLiteral base).Contains p ∨ parserShared (parseBase base) p ∨ addShared (addBase base) p ∨
    compressionShared (compressBase base) p
  exclusive p := (layoutAt s).area.Contains p ∨ (output s).Contains p

structure Call (base : Address) where
  cpu : State
  pc : cpu.pc = base
  disjoint : ∀ p, (scopeAt base cpu).exclusive p → ¬(scopeAt base cpu).shared p
  invocation : Entry (view (scopeAt base cpu) cpu)

noncomputable def Call.localCPU {base : Address} (c : Call base) : State := view (scopeAt base c.cpu) c.cpu

def Call.Environment {base : Address} (c : Call base) :=
  Crypto.ARM64.Imported.BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)

#print axioms Entry.resources

end Crypto.BlsAggregate.ARM64
