import Proofs.KzgCellChallenge.RISCVHeaderState
import Proofs.KzgCellChallenge.RISCVEndianReplay
import Proofs.KzgCellChallenge.ARMTranscriptHeader

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Poly1305.RISCV64 (Op execute)

def firstDomain (s : CPU) := execute domainCode (headerStart s)
def countDomain (s : CPU) := execute (endianCode .commitments) (firstDomain s)
def doneDomain (s : CPU) := execute (endianCode .cells) (countDomain s)
def seeded (s : CPU) := execute seedCode (doneDomain s)

theorem metadata_pc {image : Image} {base : Addr} (c : Invocation image base) :
    (headerStart c.cpu).pc = base + 84#64 := by
  have lenPC (s : CPU) : (execute lengths s).pc = s.pc + 24#64 := by rw [lengths_effect]; rfl
  have storePC (s : CPU) : (execute stores s).pc = s.pc + 18#64 := by rw [stores_effect]; rfl
  have argsPC (s : CPU) : (execute arguments s).pc = s.pc + 14#64 := by rw [arguments_effect]; rfl
  rw [headerStart, storePC, sized, lenPC, countLoaded, argsPC, framed, Crypto.HMACSHA256.RISCV64.enteredFrame_pc, c.pc]
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem metadata_args {image : Image} {base : Addr} (c : Invocation image base) :
    CountState c (headerStart c.cpu) := by
  let t := sized c.cpu
  have h := sized_arguments c
  have regs (r : Reg) (no : stores.all (fun op => !(op.target == some r)) = true) :
      (headerStart c.cpu).reg r = t.reg r := execute_keeps_register stores t r no
  exact ⟨metadata_view c,
    (regs _ (by decide)).trans h.request, (regs _ (by decide)).trans h.result,
    (regs _ (by decide)).trans h.work, (regs _ (by decide)).trans h.commitments,
    (regs _ (by decide)).trans h.entries, (regs _ (by decide)).trans h.stack⟩

theorem fixed_domain_words {image : Image} {base : Addr} (c : Invocation image base) :
    let s := headerStart c.cpu
    let work := c.cpu.reg 12#5
    (firstDomain c.cpu).mem = writeWords s.mem (work + 24#64)
      (Crypto.Kzg.CellChallenge.ARM64.prefixWord 0 0) 4 := by
  let s := headerStart c.cpu
  let work := c.args.work (c.cpu.reg 12#5)
  let domain := domainRegion base
  have h := metadata_args c
  have domainMem : domain ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)) := by simp [domain, shared, codeRegions]
  have workMem : work ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu) := by
    simp [work, exclusive]
  have extent : (24 : Nat) + 8 * 1 ≤ work.bytes := by
    change _ ≤ workExtent _ _
    unfold workExtent inputExtent
    omega
  have location : domainPtr s = domain.base := domain_linked s base (metadata_pc c)
  have loHere : s.mem.read64 domain.base = 0x414243475a4b4352#64 := by
    have word := h.view.word domainMem 0 (by change 0 + 8 ≤ 16; decide)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at word
    exact word.trans c.domainLow
  have updated := h.view.updated workMem 24 1 extent (fun _ => 0x414243475a4b4352#64)
  have view : MemoryView c (s.mem.write64 (work.base + 24#64) 0x414243475a4b4352#64) := by
    simpa [writeWords] using updated.1
  have hiHere : (s.mem.write64 (work.base + 24#64) 0x414243475a4b4352#64).read64
      (domain.base + 8#64) = 0x5f31565f5f484354#64 :=
    (view.word domainMem 8 (by change 8 + 8 ≤ 16; decide)).trans c.domainHigh
  change (execute domainCode s).mem = writeWords s.mem (work.base + 24#64) _ 4
  rw [domain_effect]
  have workR : s.reg 19#5 = work.base := h.work
  simp only [domainState, Crypto.RISCV64.memory_write, domainMemory, workR, location, loHere]
  change (((s.mem.write64 (work.base + 24#64) 0x414243475a4b4352#64).write64
    (work.base + 32#64) ((s.mem.write64 (work.base + 24#64) 0x414243475a4b4352#64).read64 (domain.base + 8#64))).write64
    (work.base + 40#64) 0x0010000000000000#64).write64 (work.base + 48#64) 0x4000000000000000#64 = _
  rw [hiHere]
  simp [writeWords, Crypto.Kzg.CellChallenge.ARM64.prefixWord, ARM64.domainLow, ARM64.domainHigh, BitVec.add_assoc]

theorem fixed_domain_pc {image : Image} {base : Addr} (c : Invocation image base) :
    (firstDomain c.cpu).pc = base + 126#64 := by
  have pc (s : CPU) : (execute domainCode s).pc = s.pc + 42#64 := by
    rw [domain_effect]; rfl
  rw [firstDomain, pc, metadata_pc c, BitVec.add_assoc]
  rfl

theorem fixed_domain_args {image : Image} {base : Addr} (c : Invocation image base) :
    CountState c (firstDomain c.cpu) := by
  let t := headerStart c.cpu
  let work := c.args.work (c.cpu.reg 12#5)
  have h := metadata_args c
  have regs (r : Reg) (stable : domainCode.all (fun op => !(op.target == some r)) = true) :
      (firstDomain c.cpu).reg r = t.reg r := execute_keeps_register domainCode t r stable
  have member : work ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu) := by simp [work, exclusive]
  have fits : (24 : Nat) + 8 * 4 ≤ work.bytes := by
    change _ ≤ workExtent _ _
    unfold workExtent inputExtent
    omega
  have copied := h.view.updated member 24 4 fits (Crypto.Kzg.CellChallenge.ARM64.prefixWord 0 0)
  have view := (fixed_domain_words c).symm ▸ copied.1
  exact ⟨view, (regs _ (by decide)).trans h.request, (regs _ (by decide)).trans h.result,
    (regs _ (by decide)).trans h.work, (regs _ (by decide)).trans h.commitments,
    (regs _ (by decide)).trans h.entries, (regs _ (by decide)).trans h.stack⟩

end Crypto.Kzg.CellChallenge.RISCV64
