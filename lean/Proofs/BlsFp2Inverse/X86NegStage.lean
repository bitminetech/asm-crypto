import Proofs.BlsFp2Inverse.X86AddOperands
import Proofs.BlsFp2Neg.X86Serial
import Proofs.BlsFpNeg.X86Path

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFpNeg (modulus modulusWords negateWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords body program clobbers body_context keeps_unclobbered
  body_serial writeWords)

private theorem body_saved (ops : List Instr) (s : Cpu) (live : s.ms = none)
    (within : ∀ i ∈ ops, i ∈ body) (r : GPR) (kept : r ∉ clobbers) :
    (execute ops s).regs.get r = s.regs.get r := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨after, unchanged⟩ := body_context i (within _ (by simp)) s live
    exact (ih _ after (fun i hi => within i (List.mem_cons_of_mem _ hi))).trans
      (unchanged r (keeps_unclobbered i (within _ (by simp)) r kept))

set_option maxRecDepth 10000 in
theorem negate_serial (s : Cpu) (live : s.ms = none)
    (pool : memoryWords s (s.rip + BitVec.ofNat 64 Crypto.BlsFpNeg.x86ModulusOffset) = modulusWords) (valid : (memoryWords s (s.regs.get .rsi)).value < modulus)
    (linkOutside : ∀ j : Fin 8, 48 ≤ (s.regs.get .rsp + BitVec.ofNat 64 j.val - s.regs.get .rdi).toNat)
    (returnOK : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let out := execute program s
    byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rdi)
      (negateWords (memoryWords s (s.regs.get .rsi))) ∧
      out.ms = none ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 := by
  let before := execute body s
  obtain ⟨written, running, _⟩ := body_serial s live pool valid
  have sp : before.regs.get .rsp = s.regs.get .rsp :=
    body_saved body s live (fun _ h => h) _ (by decide)
  have link : before.mem.readSize .q (before.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [sp, byteView_read64, byteView_read64, written, writeWords]
    exact Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ (fun j =>
      Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ (linkOutside j))
  have ready : before.stopped = false := by simp [Cpu.stopped, show before.ms = none from running]
  rw [Crypto.BlsFpNeg.X86_64.program_end s,
    Crypto.ChaCha20.X86_64.return_effect before ready (by rw [link]; exact returnOK)]
  exact ⟨written, running, link, by rw [Regs.get_set_same, sp]⟩

theorem negate_pool (base : Val) :
    codeBase base .negate + BitVec.ofNat 64 Crypto.BlsFpNeg.x86ModulusOffset = (pool base).base := by
  rw [pool_base]
  change base + BitVec.ofInt 64 x86NegDelta + BitVec.ofNat 64 Crypto.BlsFpNeg.x86ModulusOffset =
    base + BitVec.ofInt 64 x86MulDelta + BitVec.ofNat 64 Crypto.BlsFpMul.x86ModulusOffset
  simp only [BitVec.add_assoc]
  congr 1

theorem negate_grants {base : Val} {c : Invocation base} {before entry : Cpu}
    (regs : ChildRegisters .imag base c.cpu before entry) :
    Crypto.BlsFpNeg.X86_64.Grants (codeBase base .negate) c.authority entry := by
  have src : entry.regs.get .rsi = ((Slot.temporary 48).area (layout c.cpu)).base := by
    simpa [Site.sources] using regs.sources
  have dst : entry.regs.get .rdi = ((Slot.output 48).area (layout c.cpu)).base := regs.dest
  refine ⟨(c.codeRights .negate).code, ?_, ?_, ?_, ?_⟩
  · intro j fits
    simp only [Crypto.BlsFpNeg.X86_64.inputAddr, src]
    exact read_slot c (.temporary 48) (by decide) _ (slot_contains_byte c _ (by decide) j fits)
  · intro j fits
    rw [negate_pool]
    exact c.readPool.read _ (caller_region_contains_offset _ c.readPool.extent _
      (by change j < 56; omega))
  · intro j fits
    simp only [Crypto.BlsFpNeg.X86_64.resultAddr, dst]
    exact write_destination c .imag _ (slot_contains_byte c _ (by decide) j fits)
  · intro j fits
    simp only [Crypto.BlsFpNeg.X86_64.stackAddr, ← nested_return_base regs.nested]
    exact c.readStack _ (nestedFrame_inside c _ (nested_return_inside c _
      (caller_region_contains_offset _ (nested_return_valid c) _ fits)))

theorem negate_run {base : Val} {c : Invocation base} {before entry : Cpu}
    (regs : ChildRegisters .imag base c.cpu before entry) (ctx : CallContext c entry)
    (valid : (memoryWords entry (entry.regs.get .rsi)).value < modulus) :
    let out := execute program entry
    ∃ events, LinkedReplay (family base) c.authority entry events out ∧
      Crypto.BlsFpNeg.X86_64.Replay Crypto.BlsFpNeg.x86Instructions (codeBase base .negate)
        c.authority entry program events out ∧
      byteView out.mem = writeWords (byteView entry.mem) (entry.regs.get .rdi)
        (negateWords (memoryWords entry (entry.regs.get .rsi))) ∧
      out.ms = none ∧ out.rip = resume .imag base ∧
      out.regs.get .rsp = (layout c.cpu).temporary := by
  have dst : entry.regs.get .rdi = ((Slot.output 48).area (layout c.cpu)).base := regs.dest
  have pConst : memoryWords entry (entry.rip + BitVec.ofNat 64 Crypto.BlsFpNeg.x86ModulusOffset) =
      modulusWords := by
    rw [regs.pc, show target .imag base = codeBase base .negate by rfl, negate_pool, pool_base]
    exact ctx.pool
  have outside (j : Fin 8) : 48 ≤ (entry.regs.get .rsp + BitVec.ofNat 64 j.val - entry.regs.get .rdi).toNat := by
    rw [← nested_return_base regs.nested, dst]
    apply caller_outside_delta ((Slot.output 48).area (layout c.cpu))
      (slot_valid (valid_layout c) (.output 48) (by decide))
    intro cell
    have link := nested_return_inside c _ (caller_region_contains_offset _ (nested_return_valid c) _ j.isLt)
    exact nestedFrame_apart_slot c (.output 48) (by decide) _ ⟨link, cell⟩
  obtain ⟨written, running, returns, stack⟩ := negate_serial entry regs.live pConst valid outside
    (by rw [regs.returnAddress]; exact c.canonicalResume .imag)
  obtain ⟨events, path⟩ := Crypto.BlsFpNeg.X86_64.path (by exact regs.pc) (ctx.loaded .negate)
    regs.live (negate_grants regs) (c.codeRights .negate).separate
  exact ⟨events, lift_negate path, path, written, running, returns.trans regs.returnAddress,
    by rw [stack, regs.nested]; change c.cpu.regs.get .rsp - 160#64 + 8#64 = c.cpu.regs.get .rsp - 152#64; bv_omega⟩

end Crypto.BlsFp2Inverse.X86_64
