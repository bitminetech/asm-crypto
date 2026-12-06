import Proofs.KzgCellChallenge.X86IndexData

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

theorem index_ready {image : Image} {base : Val} {c : Invocation image base} {s : Cpu}
    (view : View c s.mem) (request : s.regs.get .rbp = c.request.base)
    (i : Fin c.args.entries.size) (idx : s.regs.get .r15 = BitVec.ofNat 64 i.val) (cell : Bool)
    (dest : s.regs.get .rdi = recordDest c i.val)
    (pc : s.rip = base + BitVec.ofNat 64 (indexStart cell)) (live : s.ms = none) :
    Ready c.authority s (writeIndex cell) := by
  let slot := indexSlot cell
  let start := indexStart cell
  let row := indexRegion c.request cell
  let work := c.args.work (c.cpu.regs.get .rdx)
  let offset := recordOffset c.args i.val + indexStoreOffset cell
  let bytes := if cell then 4 else 3
  let a := step (loadQ .rsi .rbp (BitVec.ofNat 64 slot) 4) s
  let b := step (tableLoad .rax) a
  let d := step reverseOp b
  have arg1 := load_effect s .rsi .rbp (BitVec.ofNat 64 slot) 4 live
  have liveA : a.ms = none := congrArg Cpu.ms arg1 |>.trans live
  have arg2 := table_load a .rax liveA
  have liveB : b.ms = none := congrArg Cpu.ms arg2 |>.trans liveA
  have arg3 := bswap_step b liveB
  have liveD : d.ms = none := congrArg Cpu.ms arg3 |>.trans liveB
  have pcA : a.rip = base + BitVec.ofNat 64 (start + 4) := by
    change (step (loadQ .rsi .rbp _ _) s).rip = _
    rw [arg1, pc, BitVec.ofNat_add, BitVec.add_assoc]
  have pcB : b.rip = base + BitVec.ofNat 64 (start + 8) := by
    change (step (tableLoad .rax) a).rip = _
    rw [arg2, pcA, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc]
    bv_omega
  have pcD : d.rip = base + BitVec.ofNat 64 (start + 11) := by
    change (step ⟨.bswap .q .rax, 3⟩ b).rip = _
    rw [arg3, pcB, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc]
    bv_omega
  have table : a.regs.get .rsi + a.regs.get .r15 * 8#64 =
      row.base + BitVec.ofNat 64 (8 * i.val) := by
    change (step (loadQ .rsi .rbp _ _) s).regs.get .rsi + (step (loadQ .rsi .rbp _ _) s).regs.get .r15 * 8#64 = _
    rw [arg1]
    simpa [Regs.get_set_same, Regs.get_set_ne, tableEntry, tableAddress] using (index_loaded view request i idx cell).2.1
  have destA : a.regs.get .rdi = s.regs.get .rdi := by
    change (step (loadQ .rsi .rbp _ _) s).regs.get .rdi = _
    rw [arg1]
    simp [Regs.get_set_ne]
  have destB : b.regs.get .rdi = a.regs.get .rdi := by
    change (step (tableLoad .rax) a).regs.get .rdi = _
    rw [arg2]
    simp [Regs.get_set_ne]
  have destD : d.regs.get .rdi + BitVec.ofNat 64 (indexStoreOffset cell) =
      work.base + BitVec.ofNat 64 offset := by
    change (step ⟨.bswap .q .rax, 3⟩ b).regs.get .rdi + _ = _
    rw [arg3]
    simp only [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rdi), destB, destA, dest]
    rw [recordDest, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have reqMem : c.request.request ∈ shared c.request (codeRegions image base c.cpu) := by
    simp [shared, RequestLayout.shared]
  have rowMem : row ∈ shared c.request (codeRegions image base c.cpu) := by
    apply List.mem_append_left
    cases cell <;> simp [row, indexRegion, RequestLayout.shared]
  have workMem : work ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) := by
    simp [work, exclusive]
  have reqFits : slot + 8 ≤ c.request.request.bytes := by cases cell <;> change _ ≤ 56 <;> decide
  have rowFits : 8 * i.val + 8 ≤ row.bytes := by change _ ≤ 8 * _; have := i.isLt; omega
  have workFits : offset + 8 ≤ work.bytes := by
    have := i.isLt
    cases cell <;> change _ ≤ workExtent _ _ <;>
      simp [offset, indexStoreOffset, recordOffset, workExtent, inputExtent] <;> omega
  have fetch1 : start + 4 ≤ 299 := by cases cell <;> decide
  have fetch2 : start + 4 + 4 ≤ 299 := by cases cell <;> decide
  have fetch3 : start + 8 + 3 ≤ 299 := by cases cell <;> decide
  have fetch4 : start + 11 + bytes ≤ 299 := by cases cell <;> decide
  have shape : writeIndex cell = [loadQ .rsi .rbp (BitVec.ofNat 64 slot) 4, tableLoad .rax, reverseOp,
      storeQ .rdi .rax (BitVec.ofNat 64 (indexStoreOffset cell)) bytes] := by cases cell <;> rfl
  rw [shape]
  apply ready_read_word c (off := start) pc fetch1 live reqMem slot reqFits
  · simp [observes, localAccesses, dataAccesses, operandAccess, loadQ, Size.bytes, Ea.addr, Ea.offset,
      request, RequestLayout.request]
  apply ready_read_word c (off := start + 4) pcA fetch2 liveA rowMem (8 * i.val) rowFits
  · simp [observes, localAccesses, dataAccesses, operandAccess, tableLoad, Size.bytes, Ea.addr, Ea.offset,
      Scale.toVal, table]
  apply ready_none c (off := start + 8) pcB fetch3 liveB rfl
  apply ready_write_word c (off := start + 11) pcD fetch4 liveD workMem offset workFits
  · simp [observes, localAccesses, dataAccesses, operandAccess, storeQ, Size.bytes, Ea.addr, Ea.offset, destD]
  · trivial

theorem exact_indices (image : Image) (cell : Bool) : checkSequence image (indexStart cell) (writeIndex cell) = true := by
  cases image <;> cases cell <;> decide +kernel

theorem index_path {image : Image} {base : Val} {c : Invocation image base} {s : Cpu}
    (view : View c s.mem) (request : s.regs.get .rbp = c.request.base)
    (i : Fin c.args.entries.size) (idx : s.regs.get .r15 = BitVec.ofNat 64 i.val) (cell : Bool)
    (dest : s.regs.get .rdi = recordDest c i.val) (pc : s.rip = base + BitVec.ofNat 64 (indexStart cell))
    (live : s.ms = none) (code : loaded (chunks image) base s) :
    ∃ events, LinkedReplay (family image base) c.authority s events (indexState cell s) ∧
      IndexEffect c i cell s ∧ events = eventsFor (writeIndex cell) s := by
  obtain ⟨events, seen, _, shape⟩ := replay_sequence (exact_indices image cell) pc c.wrapper_authority code
    (index_ready view request i idx cell dest pc live)
  exact ⟨events, index_effect cell s live ▸ seen, index_written view request i idx cell dest, shape⟩

end Crypto.Kzg.CellChallenge.X86_64
