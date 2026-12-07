import Proofs.SHA512Final.X86Restore
import Proofs.SHA512Final.ReferencePadding
import Proofs.SHA512Blocks.X86OrdinaryFinalBytes

namespace Crypto.SHA512Final.X86_64

open X86 Crypto.Baseline
open Crypto.Reference.SHA512Block (Block)
open Crypto.Reference.SHA512Digest (blockAt firstPadBlock lastPadBlock)
open Crypto.Reference.SHA512Final (Input)
open Crypto.Reference.SHA512Blocks (readBlocks)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64 (addresses argumentBlocks snapshot returned)
open Crypto.SHA512Blocks.X86_64.Caller (paddingCount digestCore savedRead clearMemoryEquation
  lengthWords resetIndex pathKeepsByte)
open Crypto.SHA512OneShot (blockFromBytes readBlock_fromOctets firstPad_fromOctets lastPad_fromOctets
  encodedLengthMemory encodedLength_outside encodedLength_bytes)
open Crypto.SHA512OneShot.X86_64 (zeroPrefix_effect clearIndex clearPrefix clearPrefix_effect finalLength_memory clearMemory lengthRead_effect length_keepsReg)
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20 (readBytes)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_delta read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

def TailLoaded (s : Cpu) (input : Input) : Prop :=
  ∀ j : Fin (input.count.toNat % 128),
    s.mem.read (s.regs.get .rdi + 72#64 + BitVec.ofNat 64 j.val) = (input.tail.get j).toBitVec

structure PaddingOctets (s : Cpu) (input : Input) : Prop where
  tail : TailLoaded (s := {s with mem := (selected s input).mem}) input
  marker : (selected s input).mem.read (s.regs.get .rdi + 72#64 + BitVec.ofNat 64 (input.count.toNat % 128)) = 128#8
  zeros : ∀ j, input.count.toNat % 128 < j → j < 128 →
    (selected s input).mem.read (s.regs.get .rdi + 72#64 + BitVec.ofNat 64 j) = 0#8

private theorem saved_buffer_byte {base a s input} (entry : Entry base a s input) (j : Nat) (fit : j < 128) :
    (finalSaved s).mem.read (s.regs.get .rdi + 72#64 + BitVec.ofNat 64 j) =
      s.mem.read (s.regs.get .rdi + 72#64 + BitVec.ofNat 64 j) := by
  let p := s.regs.get .rdi + 72#64 + BitVec.ofNat 64 j
  have ctx : (context s).Contains p := by
    dsimp only [p]
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset (context s) entry.contextValid _ (by change 72 + j < 200; omega)
  exact savedRead s entry.live p (caller_outside_delta (saved s) entry.savedValid p
    (fun inside => entry.savedContext p ⟨ctx, inside⟩))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem selected_octets {base a s input} (entry : Entry base a s input) (tail : TailLoaded s input) :
    PaddingOctets s input := by
  let mark := finalMarked s
  let saved := finalSaved s
  let pivot := input.count.toNat % 128
  let n := paddingCount input.count
  let loop := zeroPrefix mark n
  let buffer := s.regs.get .rdi + 72#64
  have bound : pivot < 128 := Nat.mod_lt _ (by decide)
  have step := opening entry
  have prep := buffer_admitted entry
  have total : pivot + 1 + n = 128 := by unfold n paddingCount; omega
  have made := zeroPrefix_effect mark (pivot + 1) prep.input n total.le
  have pointer : mark.regs.get .r12 = buffer :=
    step.marker.buffer.trans (congrArg (· + 72#64) (savedContext s entry.live))
  have placed : saved.regs.get .rdi + 72#64 + (input.count &&& 127#64) = buffer + BitVec.ofNat 64 pivot :=
    congrArg₂ (· + ·) (congrArg (· + 72#64) (savedContext s entry.live)) (markerOffset input.count)
  have write : mark.mem = saved.mem.write (buffer + BitVec.ofNat 64 pivot) 128#8 :=
    step.marker.memory.trans (congrArg (fun p => saved.mem.write p 128#8) placed)
  have selectedByte (p : Val) : (selected s input).mem.read p = loop.mem.read p :=
    congrArg (fun m : Mem => m.read p) (selection entry).memory
  have index (j : Nat) (fit : j < 128) : (buffer + BitVec.ofNat 64 j - mark.regs.get .r12).toNat = j := by
    rw [pointer, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · intro j
    let p := buffer + BitVec.ofNat 64 j.val
    have fit := j.isLt.trans bound
    have stay : p ≠ buffer + BitVec.ofNat 64 pivot := by
      intro equal
      have delta := congrArg (fun q : Val => (q - mark.regs.get .r12).toNat) equal
      have same := (index j.val fit).symm.trans (delta.trans (index pivot bound))
      exact Nat.ne_of_lt j.isLt same
    have untouched : mark.mem.read p = saved.mem.read p :=
      (congrArg (fun m : Mem => m.read p) write).trans (Mem.read_write_ne _ _ _ _ stay)
    have smaller : (p - mark.regs.get .r12).toNat < pivot + 1 :=
      (congrArg (· < pivot + 1) (index j.val fit)).mpr (by have := j.isLt; omega)
    exact (selectedByte p).trans ((made.preserved p (.inl smaller)).trans
      (untouched.trans ((saved_buffer_byte entry j.val fit).trans (tail j))))
  · let p := buffer + BitVec.ofNat 64 pivot
    have marked : mark.mem.read p = 128#8 := (congrArg (fun m : Mem => m.read p) write).trans (by simp [p])
    have atMarker : (p - mark.regs.get .r12).toNat < pivot + 1 :=
      (congrArg (· < pivot + 1) (index pivot bound)).mpr (by omega)
    exact (selectedByte p).trans ((made.preserved p (.inl atMarker)).trans marked)
  · intro j after fits
    exact (selectedByte (buffer + BitVec.ofNat 64 j)).trans
      ((congrArg (fun p : Val => loop.mem.read (p + BitVec.ofNat 64 j)) pointer).symm.trans
        (made.zero j (by omega) (by omega)))

private theorem blockReadGaps {base a s input} (entry : BorrowEntry base a s input) (j : Nat) (fit : j < 128) :
    let p := s.regs.get .rdi + 72#64 + BitVec.ofNat 64 j
    8 ≤ (p - (s.regs.get .rsp - 56#64)).toNat ∧ 8 ≤ (p - (s.regs.get .rsp - 64#64)).toNat := by
  let p := s.regs.get .rdi + 72#64 + BitVec.ofNat 64 j
  have ctx : (context s).Contains p := by
    dsimp only [p]
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ entry.contextValid _ (by change 72 + j < 200; omega)
  have gap (start : Nat) (fits : start + 8 ≤ 760) : 8 ≤
      (p - ((stack s).base + BitVec.ofNat 64 start)).toNat := by
    let slot := regionSlice (stack s) start 8
    exact caller_outside_delta slot (regionSlice_valid _ _ _ entry.stackValid fits) p
      (fun inside => entry.stateStack p ⟨ctx, regionSlice_inside _ _ _ entry.stackValid fits p inside⟩)
  have count (r : Val) : r - 56#64 = r - 760#64 + 704#64 := by bv_omega
  have link (r : Val) : r - 64#64 = r - 760#64 + 696#64 := by bv_omega
  change 8 ≤ (p - (s.regs.get .rsp - 56#64)).toNat ∧ 8 ≤ (p - (s.regs.get .rsp - 64#64)).toNat
  rw [count, link]
  exact ⟨gap 704 (by decide), gap 696 (by decide)⟩

set_option maxRecDepth 8192 in
theorem extra_octets {base a s input} (entry : BorrowEntry base a s input)
    (tail : TailLoaded s input) (long : 112 ≤ input.count.toNat % 128) :
    let core := digestCore true (selected s input)
    blockFromBytes (byteView core.mem) (addresses core).data = firstPadBlock (paddingWitness input) := by
  let core := digestCore true (selected s input)
  let ptr := s.regs.get .rdi + 72#64
  have extra := extra_block entry long
  have choose := selection entry.toEntry
  have bytes := selected_octets entry.toEntry tail
  have bound := Nat.mod_lt input.count.toNat (by decide : 0 < 128)
  have keep (j : Nat) (fit : j < 128) :
      (byteView core.mem).read8 (ptr + BitVec.ofNat 64 j) = (selected s input).mem.read (ptr + BitVec.ofNat 64 j) := by
    have gaps := blockReadGaps entry j fit
    rw [byteView_read]
    exact digest_keeps_other extra.placed choose.live choose.stack _ gaps.1 gaps.2
  have address : (addresses core).data = ptr := extra.placed.geometry.data
  change blockFromBytes (byteView core.mem) (addresses core).data = _
  rw [address]
  apply firstPad_fromOctets
  · simpa only [paddingWitness_size] using long
  · intro j fits
    have fit : j < input.count.toNat % 128 := by simpa only [paddingWitness_size] using fits
    have raw := (keep j (fit.trans bound)).trans (bytes.tail ⟨j, fit⟩)
    exact ((congrArg UInt8.ofBitVec raw).trans (UInt8.ofBitVec_toBitVec _)).trans (paddingWitness_tail input j fit).symm
  · rw [paddingWitness_size]
    exact (keep _ bound).trans bytes.marker
  · intro j after fit
    exact (keep j fit).trans (bytes.zeros j (by simpa only [paddingWitness_size] using after) fit)

private theorem readArrayByte (m : Arm64.Memory) (p : Val) (n j : Nat) (h : j < n) :
    (readBytes m p n).toArray[j]! = UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 j)) := by
  have size : (readBytes m p n).toArray.size = n := Vector.size_toArray _
  have fit : j < (readBytes m p n).toArray.size := (congrArg (j < ·) size).mpr h
  refine (getElem!_pos _ j fit).trans ?_
  rw [Vector.getElem_toArray]
  change (Vector.ofFn (fun i : Fin n => UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i.val))))[j] = _
  exact Vector.getElem_ofFn h

private theorem snapshot_padded_block (m : Arm64.Memory) (p : Val) (b : Block)
    (encoded : blockFromBytes m p = b) :
    readBlocks (readBytes m p 128).toArray 1 = [b] := by
  let bytes := readBytes m p 128
  have size : 128 ≤ bytes.toArray.size := le_of_eq (Vector.size_toArray _).symm
  have memory : blockFromBytes m p = blockAt bytes.toArray 0 := by
    apply readBlock_fromOctets _ _ _ _ size
    intro j fits
    rw [Nat.zero_add]
    exact (readArrayByte m p 128 j fits).symm
  have one (data : Array UInt8) : readBlocks data 1 = [blockAt data 0] := rfl
  exact (one bytes.toArray).trans (congrArg (fun v => [v]) (memory.symm.trans encoded))

theorem snapshot_one (s : Cpu) (b : Block)
    (encoded : blockFromBytes (byteView s.mem) (addresses s).data = b) :
    argumentBlocks (snapshot s 1#64) = [b] :=
  snapshot_padded_block (byteView s.mem) (addresses s).data b encoded

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3900000 in
theorem last_octets {base a s input} (entry : BorrowEntry base a s input) (tail : TailLoaded s input) :
    let core := lastEntry s input
    blockFromBytes (byteView core.mem) (addresses core).data = lastPadBlock (paddingWitness input) := by
  let ready := lengthReady s input
  let written := lengthWords ready
  let core := lastEntry s input
  let ptr := s.regs.get .rdi + 72#64
  have before := length_ready entry
  have placed := last_dispatch entry
  have count : ready.mem.readSize .q (ready.regs.get .rbx + 64#64) = input.count :=
    (congrArg (fun p : Val => ready.mem.readSize .q (p + 64#64)) before.state).trans before.count
  have writtenMemory : byteView written.mem = encodedLengthMemory (byteView ready.mem) (ptr + 112#64) input.count :=
    (finalLength_memory ready _ before.live count).trans
      (congrArg (fun q => encodedLengthMemory (byteView ready.mem) (q + 112#64) input.count) before.buffer)
  have len := lengthRead_effect ready before.live input.count count
  have live : written.ms = none := (finalLengthStore_effect (finalLengthReady ready) len.live).live
  have stack := (length_keepsReg ready before.live input.count count .rsp (by decide) (by decide)).trans before.stack
  have coreByte (j : Nat) (fit : j < 128) :
      (byteView core.mem).read8 (ptr + BitVec.ofNat 64 j) =
        (encodedLengthMemory (byteView ready.mem) (ptr + 112#64) input.count).read8 (ptr + BitVec.ofNat 64 j) := by
    have gaps := blockReadGaps entry j fit
    have unchanged := digest_keeps_other placed.placed live stack (ptr + BitVec.ofNat 64 j) gaps.1 gaps.2
    exact ((byteView_read _ _).trans (unchanged.trans (byteView_read _ _).symm)).trans
      (congrArg (fun mem : Arm64.Memory => mem.read8 (ptr + BitVec.ofNat 64 j)) writtenMemory)
  have firstBytes (j : Nat) (fits : j < 112) :
      (byteView core.mem).read8 (ptr + BitVec.ofNat 64 j) = ready.mem.read (ptr + BitVec.ofNat 64 j) := by
    have delta : 16 ≤ (ptr + BitVec.ofNat 64 j - (ptr + 112#64)).toNat := by
      have cancel (p k : Val) : p + k - (p + 112#64) = k - 112#64 := by bv_omega
      rw [cancel]
      exact (show ∀ i : Fin 112, 16 ≤ (BitVec.ofNat 64 i.val - 112#64).toNat by decide +kernel) ⟨j, fits⟩
    exact (coreByte j (by omega)).trans ((read8_of_cell _ (encodedLength_outside _ _ _ _ delta)).trans (byteView_read _ _))
  have offset (i : Fin 16) : ptr + BitVec.ofNat 64 (112 + i.val) = ptr + 112#64 + BitVec.ofNat 64 i.val := by
    exact (congrArg (ptr + ·) (BitVec.ofNat_add 112 i.val)).trans
      (BitVec.add_assoc ptr 112#64 (BitVec.ofNat 64 i.val)).symm
  have source (j : Nat) (short : input.count.toNat % 128 < 112) (fits : j < 112) :
      (byteView core.mem).read8 (ptr + BitVec.ofNat 64 j) =
        (selected s input).mem.read (ptr + BitVec.ofNat 64 j) := by
    have choose : ready = selected s input := if_pos short
    exact (firstBytes j fits).trans (congrArg (fun u : Cpu => u.mem.read (ptr + BitVec.ofNat 64 j)) choose)
  have padded := selected_octets entry.toEntry tail
  have addr : (addresses core).data = ptr := placed.placed.geometry.data
  change blockFromBytes (byteView core.mem) (addresses core).data = _
  rw [addr]
  apply lastPad_fromOctets
  · intro shortWitness
    have short : input.count.toNat % 128 < 112 := by simpa only [paddingWitness_size] using shortWitness
    refine ⟨?_, ?_, ?_⟩
    · intro j fits
      have bound : j < input.count.toNat % 128 := by simpa only [paddingWitness_size] using fits
      have byte := (source j short (bound.trans short)).trans (padded.tail ⟨j, bound⟩)
      exact ((congrArg UInt8.ofBitVec byte).trans (UInt8.ofBitVec_toBitVec _)).trans (paddingWitness_tail input j bound).symm
    · rw [paddingWitness_size]
      exact (source _ short short).trans padded.marker
    · intro j after fits
      exact (source j short fits).trans (padded.zeros j (by simpa only [paddingWitness_size] using after) (by omega))
  · intro long j fits
    have rest : 112 ≤ input.count.toNat % 128 := by simpa only [paddingWitness_size] using long
    have choose : ready = clearAfterExtra s input := if_neg (Nat.not_lt_of_ge rest)
    exact (firstBytes j fits).trans ((congrArg (fun u : Cpu => u.mem.read (ptr + BitVec.ofNat 64 j)) choose).trans
      ((clear_extra entry rest).zero j fits))
  · intro i
    have octet := coreByte (112 + i.val) (by have := i.isLt; omega)
    rw [offset i] at octet
    have value := encodedLength_bytes (byteView ready.mem) (ptr + 112#64) input.count i
    rw [paddingWitness_size, offset i]
    exact (congrArg UInt8.ofBitVec (octet.trans value)).trans (UInt8.ofBitVec_toBitVec _)

end Crypto.SHA512Final.X86_64
