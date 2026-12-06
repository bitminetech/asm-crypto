import Proofs.KzgCellChallenge.X86HeaderState
import Proofs.KzgCellChallenge.ARMTranscriptHeader

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords)

def fixedHeader (s : Cpu) := fixedDomain (headerStart s)
def fullHeader (s : Cpu) := domainCounts (fixedHeader s)
def seeded (s : Cpu) := run seedCode (fullHeader s)

theorem metadata_pc {image : Image} {base : Val} (c : Invocation image base) :
    (headerStart c.cpu).rip = base + 69#64 := by
  have store (s : Cpu) (h : s.ms = none) : (run countStores s).rip = s.rip + 22#64 := (count_stores s h).2.1
  have arg (s : Cpu) (h : s.ms = none) : (run arguments s).rip = s.rip + 17#64 := by rw [arguments_effect _ h]; rfl
  have fr : (framed c.cpu).rip = c.cpu.rip + 14#64 := Crypto.HMACSHA256.X86_64.entered_frame_pc .key c.cpu
  have live : (framed c.cpu).ms = none := (Crypto.HMACSHA256.X86_64.entered_frame_live .key _).trans c.live
  rw [headerStart, store _ (sized_args c).live, sized, (arithmetic _ (counts_loaded c).live).pc,
    countLoaded, arg _ live, fr, c.pc]
  simp only [BitVec.add_assoc]; rfl

theorem fixed_header_memory {image : Image} {base : Val} (c : Invocation image base) :
    let s := headerStart c.cpu
    let work := c.cpu.regs.get .rdx
    (fixedHeader c.cpu).mem = (((s.mem.writeSize .q (work + 24#64) 0x414243475a4b4352#64).writeSize
      .q (work + 32#64) 0x5f31565f5f484354#64).writeSize .q (work + 40#64) 0x0010000000000000#64).writeSize
      .q (work + 48#64) 0x4000000000000000#64 := by
  let s := headerStart c.cpu
  let work := c.args.work (c.cpu.regs.get .rdx)
  have st := metadata_state c
  have sharedPool : domainRegion base ∈ shared c.request (codeRegions image base c.cpu) := by simp [shared, codeRegions]
  have writable : work ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) :=
    by simp [work, exclusive]
  have low := (st.view.word (r := domainRegion base) sharedPool 0 (by change 8 ≤ 16; decide)).trans (by simpa using c.domainLow)
  have room : 24 + 8 ≤ work.bytes := by change _ ≤ workExtent _ _; unfold workExtent inputExtent; omega
  have after := (st.view.writeWord writable 24 room 0x414243475a4b4352#64).1
  have high := (after.word (r := domainRegion base) sharedPool 8 (by change 16 ≤ 16; decide)).trans c.domainHigh
  have addr := literal_addresses (headerStart c.cpu) base (metadata_pc c)
  simp only [fixedHeader, fixedDomain, addr.1, addr.2, st.work]
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at low
  change ((s.mem.writeSize .q (c.cpu.regs.get .rdx + 24#64) 0x414243475a4b4352#64).readSize .q
    ((domainRegion base).base + 8#64)) = _ at high
  rw [low, high]

theorem full_header_memory {image : Image} {base : Val} (c : Invocation image base) :
    byteView (fullHeader c.cpu).mem = writeWords (byteView (headerStart c.cpu).mem) (c.cpu.regs.get .rdx + 24#64)
      (ARM64.prefixWord (BitVec.ofNat 64 c.args.commitments.size) (BitVec.ofNat 64 c.args.entries.size)) 6 := by
  have st := metadata_state c
  have reg (r : GPR) (h : GPR.rax ≠ r) :
      (fixedHeader c.cpu).regs.get r = (headerStart c.cpu).regs.get r := by
    simp only [fixedHeader, fixedDomain, Regs.get_set_ne _ _ _ _ h]
  simp only [fullHeader, domainCounts, reg .r12 (by decide), reg .r13 (by decide), reg .r14 (by decide),
    st.work, st.commitments, st.entries, fixed_header_memory, byteView_write64]
  simp [writeWords, ARM64.prefixWord, ARM64.domainLow, ARM64.domainHigh, BitVec.add_assoc]

end Crypto.Kzg.CellChallenge.X86_64
