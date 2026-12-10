import Proofs.BlsG1Neg.X86FramePreserve

namespace Crypto.BlsG1Neg.X86Profiles
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def complete (accelerated : Bool) (s : Cpu) : Cpu := execute afterCall (afterFp accelerated s)

theorem Invocation.outerLink {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :
    (afterFp accelerated c.cpu).mem.readSize .q (c.cpu.regs.get .rsp) =
      c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro i
  let p := c.cpu.regs.get .rsp + BitVec.ofNat 64 i.val
  have inside : (returnRegion c.cpu).Contains p := caller_region_contains_offset _ c.returnExtent _ i.isLt
  have outside := c.separation p (.inr (.inr (.inr (.inr inside))))
  exact c.childPreserves p (fun hit => outside (.inl hit)) (fun hit => outside (.inr hit))

set_option maxRecDepth 8192 in
theorem Invocation.serialReturn {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :
    (complete accelerated c.cpu).regs.get .rax = 0#64 ∧
    (complete accelerated c.cpu).regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (complete accelerated c.cpu).rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    (complete accelerated c.cpu).ms = none ∧
    (complete accelerated c.cpu).mem = (afterFp accelerated c.cpu).mem := by
  have child := c.childSerial
  have stack := child.2.2.2.1
  have returnAddress : (afterFp accelerated c.cpu).regs.get .rsp + 104#64 = c.cpu.regs.get .rsp := by
    rw [stack]
    simp [stageAddress, BitVec.sub_add_cancel]
  have canon : canonical ((afterFp accelerated c.cpu).mem.readSize .q
      ((afterFp accelerated c.cpu).regs.get .rsp + 104#64)) = true := by
    rw [returnAddress, c.outerLink]
    exact c.returnCanonical
  have done := frame_exit (afterFp accelerated c.cpu) child.2.1 canon
  change Returned _ (complete accelerated c.cpu) at done
  refine ⟨done.status, ?_, ?_, done.live.trans child.2.1, done.memory⟩
  · rw [done.stack, stack]
    simp [stageAddress]
    bv_decide
  · rw [done.link, returnAddress, c.outerLink]

#print axioms Invocation.serialReturn
end Crypto.BlsG1Neg.X86Profiles
