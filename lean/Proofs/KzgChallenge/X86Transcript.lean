import Proofs.KzgChallenge.X86Capacity
import Proofs.KzgChallenge.X86Invocation
import Proofs.HMACSHA256.X86FrameMemory

set_option autoImplicit false

namespace Crypto.Kzg.Challenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.HMACSHA256.X86_64 (enteredFrame frame_saved_outside store64_outside
  entered_frame_register entered_frame_stack entered_frame_pc entered_frame_live entered_frame_direction
  savedBase)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.HMACSHA256 (copy_offset_distance regionSlice regionSlice_valid regionSlice_inside)

def framed (s : Cpu) : Cpu := enteredFrame .key s
def passed (s : Cpu) : Cpu :=
  { s with
    flags := Flags.sub .q (s.mem.readSize .q (s.regs.get .rdx)) 131240#64 s.flags
    rip := s.rip + 13#64 }

def annotated (s : Cpu) : Cpu := writeMetadata (savedArguments (passed (framed s)))
def prefixed (s : Cpu) : Cpu := writtenDomain (annotated s)
def blobStart (s : Cpu) : Cpu := readyBlob (prefixed s)

def prefixWord (i : Nat) : Val :=
  [131200#64, 24#64, 131152#64, domainLowWord, domainHighWord, 0#64, blobSizeWord][i]!

theorem annotated_regs (s : Cpu) :
    (annotated s).regs.get .rbx = s.regs.get .rcx ∧
    (annotated s).regs.get .rbp = s.regs.get .rdi ∧
    (annotated s).regs.get .r12 = s.regs.get .rsi ∧
    (annotated s).regs.get .r13 = scratchData s := by
  simp (config := {decide := true}) [annotated, passed, scratchData, framed, writeMetadata, savedArguments, entered_frame_register,
    Regs.get_set_same, Regs.get_set_ne]

theorem annotated_pc (s : Cpu) : (annotated s).rip = s.rip + 64#64 := by
  change (framed s).rip + 13#64 + 13#64 + 24#64 = _
  simp only [framed, entered_frame_pc, BitVec.add_assoc]
  rfl

theorem blob_cursor (s : Cpu) :
    (blobStart s).regs.get .rsi = s.regs.get .rdi ∧
    (blobStart s).regs.get .rdi = scratchData s + 56#64 ∧
    (blobStart s).regs.get .rcx = 131072#64 ∧
    (blobStart s).rip = s.rip + 120#64 := by
  have regs := annotated_regs s
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa (config := {decide := true}) [blobStart, readyBlob, prefixed, writtenDomain, Regs.get_set_ne] using regs.2.1
  · simp (config := {decide := true}) [blobStart, readyBlob, prefixed, writtenDomain, Regs.get_set_ne, regs.2.2.2]
  · rfl
  · change (annotated s).rip + 44#64 + 12#64 = _
    rw [annotated_pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl

private def metadataMemory (m : Mem) (p : Val) : Mem :=
  ((m.writeSize .q p 131200#64).writeSize .q (p + 8#64) 24#64).writeSize .q (p + 16#64) 131152#64

private def domainMemory (m : Mem) (p : Val) : Mem :=
  let pair := (m.writeSize .q (p + 24#64) domainLowWord).writeSize .q (p + 32#64) domainHighWord
  (pair.writeSize .q (p + 40#64) 0#64).writeSize .q (p + 48#64) blobSizeWord

private theorem metadata_mem (s : Cpu) :
    (writeMetadata (savedArguments s)).mem = metadataMemory s.mem (scratchData s) := by
  simp (config := {decide := true}) [writeMetadata, savedArguments, metadataMemory, Regs.get_set_same, scratchData]

private theorem domain_mem (s : Cpu) :
    (writtenDomain s).mem = domainMemory s.mem (s.regs.get .r13) := rfl

private theorem annotated_mem (s : Cpu) :
    (annotated s).mem = metadataMemory (framed s).mem (scratchData s) := by
  rw [annotated, metadata_mem]
  simp [passed, scratchData, framed, entered_frame_register .key _ .rdx (by decide)]

set_option maxHeartbeats 2000000 in
private theorem prefix_writes (m : Mem) (base : Val) :
    byteView (domainMemory (metadataMemory m base) base) = writeWords (byteView m) base prefixWord 7 := by
  have p0 : prefixWord 0 = 131200#64 := rfl
  have p1 : prefixWord 1 = 24#64 := rfl
  have p2 : prefixWord 2 = 131152#64 := rfl
  have p3 : prefixWord 3 = domainLowWord := rfl
  have p4 : prefixWord 4 = domainHighWord := rfl
  have p5 : prefixWord 5 = 0#64 := rfl
  have p6 : prefixWord 6 = blobSizeWord := rfl
  simp only [domainMemory, metadataMemory, byteView_write64, writeWords, p0, p1, p2, p3, p4, p5, p6]
  change _ = ((((((((byteView m).write64 (base + 0#64) 131200#64).write64
    (base + 8#64) 24#64).write64 (base + 16#64) 131152#64).write64
    (base + 24#64) domainLowWord).write64 (base + 32#64) domainHighWord).write64
    (base + 40#64) 0#64).write64 (base + 48#64) blobSizeWord)
  rw [BitVec.add_zero]

theorem prefix_memory (s : Cpu) :
    byteView (blobStart s).mem = writeWords (byteView (framed s).mem) (scratchData s) prefixWord 7 := by
  change byteView (writtenDomain (annotated s)).mem = _
  rw [domain_mem, annotated_mem, (annotated_regs s).2.2.2]
  exact prefix_writes _ _

theorem word_frame (m n : Mem) (p : Val)
    (same : ∀ i < 8, m.read (p + BitVec.ofNat 64 i) = n.read (p + BitVec.ofNat 64 i)) :
    m.readSize .q p = n.readSize .q p :=
  Mem.readN_congr _ _ _ _ same

theorem framed_frame {image : Image} {base : Val} (c : Invocation image base) (p : Val)
    (outside : ¬(ownedStack c.cpu).Contains p) : (framed c.cpu).mem.read p = c.cpu.mem.read p := by
  have member : ownedStack c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have all := c.valid (ownedStack c.cpu) (List.mem_append_right _ member)
  have away := caller_outside_delta (ownedStack c.cpu) all p outside
  have relative : savedBase c.cpu = (ownedStack c.cpu).base + 520#64 := by
    change c.cpu.regs.get .rsp - 48#64 = c.cpu.regs.get .rsp - 568#64 + 520#64
    bv_omega
  apply frame_saved_outside
  change 568 ≤ (p - (ownedStack c.cpu).base).toNat at away
  rw [relative, ← show BitVec.ofNat 64 520 = 520#64 from rfl, copy_offset_distance _ _ _ (by omega)]
  omega

set_option maxHeartbeats 2000000 in
theorem annotated_frame {image : Image} {base : Val} (c : Invocation image base) (p : Val)
    (outsideStack : ¬(ownedStack c.cpu).Contains p)
    (outsideWork : ¬(workRegion c.cpu).Contains p) : (annotated c.cpu).mem.read p = c.cpu.mem.read p := by
  have valid := c.valid (workRegion c.cpu) (List.mem_append_right _ (by simp [exclusiveRegions]))
  have away := caller_outside_delta (workRegion c.cpu) valid p outsideWork
  change 131232 ≤ (p - scratchData c.cpu).toNat at away
  have store (off : Nat) (small : off ≤ 16) :
      8 ≤ (p - (scratchData c.cpu + BitVec.ofNat 64 off)).toNat := by
    rw [copy_offset_distance _ _ _ (by omega)]
    omega
  rw [annotated_mem]
  unfold metadataMemory
  rw [store64_outside _ _ _ _ (store 16 (by decide)),
    store64_outside _ _ _ _ (store 8 (by decide)), store64_outside _ _ _ _ (by omega)]
  exact framed_frame c p outsideStack

end Crypto.Kzg.Challenge.X86_64
