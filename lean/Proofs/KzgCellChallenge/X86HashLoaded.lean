import Proofs.KzgCellChallenge.X86HashEntry
import Proofs.KzgCellChallenge.X86WriteWord
import Proofs.KzgCellChallenge.HashCall

set_option maxRecDepth 8192

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64 (Event ImageLoaded byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.Kzg.Challenge.X86_64 (word_frame)

theorem hash_loaded {image : Image} {base : Val} (c : Invocation image base) {s : Cpu}
    {events : List Event} (path : LinkedReplay (family image base) c.authority c.cpu events s) :
    ImageLoaded (callTarget image base true) s.mem := by
  intro i valid
  let h := hashRegion image base
  have mem : h ∈ shared c.request (codeRegions image base c.cpu) := by simp [h, shared, codeRegions, executableRegions]
  have size := c.geometry.valid h (List.mem_append_left _ mem)
  have seen := caller_region_contains_offset h size i valid
  have exec := c.executable h (by simp [h, executableRegions]) _ seen
  have readonly := c.executableReadonly _ exec
  have noWrite := path.keeps_unwritable _ readonly
  exact noWrite.trans (c.hashLoaded i valid)

theorem encoded_push {image : Image} {base : Val} (c : Invocation image base) {s args : Cpu}
    (run : EncodedByteList (byteView s.mem) (c.cpu.regs.get .rdx) c.args.sha)
    (memory : args.mem = s.mem) (sp : args.regs.get .rsp = c.cpu.regs.get .rsp - 56#64) :
    EncodedByteList (byteView (called image base true args).mem) (c.cpu.regs.get .rdx)
      c.args.sha := by
  let workspace := c.args.work (c.cpu.regs.get .rdx)
  have stackIn : frame c.cpu ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) := by simp [workspace, exclusive]
  have workIn : workspace ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) := by simp [workspace, exclusive]
  have valid := c.geometry.valid _ (List.mem_append_right _ stackIn)
  have work := c.geometry.valid _ (List.mem_append_right _ workIn)
  have ptr : args.regs.get .rsp - 8#64 = (frame c.cpu).base + BitVec.ofNat 64 504 := by
    change args.regs.get .rsp - 8#64 = c.cpu.regs.get .rsp - 568#64 + BitVec.ofNat 64 504
    rw [sp]
    bv_omega
  have unchanged (p : Val) (here : workspace.Contains p) :
      (byteView (called image base true args).mem).read8 p = (byteView s.mem).read8 p := by
    rw [Crypto.X86_64.byteView_read, Crypto.X86_64.byteView_read, (call_registers image base true args).2.2.1, memory]
    apply store64_outside
    rw [ptr, Crypto.HMACSHA256.copy_offset_distance _ _ _ (by
      have a := caller_outside_delta (frame c.cpu) valid p (fun h => c.geometry.workStack p ⟨here, h⟩)
      change 568 ≤ (p - (frame c.cpu).base).toNat at a
      omega)]
    have a := caller_outside_delta (frame c.cpu) valid p (fun h => c.geometry.workStack p ⟨here, h⟩)
    change 568 ≤ (p - (frame c.cpu).base).toNat at a
    omega
  have read (off : Nat) (fits : off + 8 ≤ workspace.bytes) :
      (byteView (called image base true args).mem).read64 (c.cpu.regs.get .rdx + BitVec.ofNat 64 off) =
        (byteView s.mem).read64 (c.cpu.regs.get .rdx + BitVec.ofNat 64 off) := by
    rw [← Crypto.X86_64.byteView_read64, ← Crypto.X86_64.byteView_read64]
    apply word_frame
    intro j hj
    rw [← Crypto.X86_64.byteView_read, ← Crypto.X86_64.byteView_read, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact unchanged _ (caller_region_contains_offset workspace work _ (by omega))
  have capacity : 24 + c.args.sha.bytes.size + 32 = workspace.bytes := by
    change 24 + (message c.args.commitments c.args.entries).bytes.size + 32 = workExtent _ _
    rw [message_size]
    unfold workExtent inputExtent
    omega
  have basic : 72 ≤ workspace.bytes := by change _ ≤ workExtent _ _; unfold workExtent inputExtent; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have zero := read 0 (by omega)
    simp only [BitVec.add_zero] at zero
    exact zero.trans run.size
  · exact (read 8 (by omega)).trans run.offset
  · exact (read 16 (by omega)).trans run.count
  · intro i
    have iLt := i.isLt
    change (byteView (called image base true args).mem).read8
      (c.cpu.regs.get .rdx + BitVec.ofNat 64 (24 + i.val)) = _
    exact (unchanged _ (caller_region_contains_offset workspace work _ (by omega))).trans
      (run.bytes i)

end Crypto.Kzg.CellChallenge.X86_64
