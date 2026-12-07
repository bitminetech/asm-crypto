import Proofs.SHA512Blocks.X86OrdinaryTailBytes
import Proofs.SHA512OneShot.PaddingOctets
import Proofs.SHA512OneShot.X86WrittenLength

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Block)
open Crypto.Reference.SHA512Blocks (readBlocks)
open Crypto.Reference.SHA512Digest (blockAt firstPadBlock lastPadBlock)
open Crypto.X86_64 (byteView byteView_read byteView_write64)
open Crypto.SHA512Block.X86_64
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.SHA512OneShot.X86_64 (clearIndex clearPrefix clearPrefix_effect clearMemory finalLength_memory)
open Crypto.SHA512OneShot (blockFromBytes readBlock_fromOctets firstPad_fromOctets lastPad_fromOctets encodedLengthMemory encodedLength_outside encodedLength_bytes)
open Crypto.ChaCha20 (readBytes)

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

private theorem snapshot_one (s : Cpu) (b : Block)
    (encoded : blockFromBytes (byteView s.mem) (addresses s).data = b) :
    argumentBlocks (snapshot s 1#64) = [b] :=
  snapshot_padded_block (byteView s.mem) (addresses s).data b encoded

private theorem blockDataGaps (sp : Val) (j : Fin 128) :
    let p := sp - 192#64 + BitVec.ofNat 64 j.val
    8 ≤ (p - (sp - 328#64)).toNat ∧ 8 ≤ (p - (sp - 336#64)).toNat := by
  have cancel (p a b : Val) : p + a - (p + b) = a - b := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      p + a = a + p := by ac_rfl
      _ = (a - b + b) + p := by rw [BitVec.sub_add_cancel]
      _ = (a - b) + (p + b) := by ac_rfl
  simp only [BitVec.sub_eq_add_neg sp, BitVec.add_assoc, cancel]
  revert j
  decide +kernel

private theorem suffixArrayByte (m : ByteList) (j : Nat) (fits : j < tailLength m) :
    m.bytes[128 * (m.bytes.size / 128) + j]! = m.bytes.data[m.bytes.data.size / 128 * 128 + j]! := by
  have bound : 128 * (m.bytes.size / 128) + j < m.bytes.size := by
    have := Nat.mod_add_div m.bytes.size 128
    change j < m.bytes.size % 128 at fits
    omega
  rw [show m.bytes.data.size = m.bytes.size from rfl, ← Nat.mul_comm 128]
  rw [getElem!_pos m.bytes _ bound, getElem!_pos m.bytes.data _ bound]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2300000 in
theorem ordinaryExtraBlockBytes {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (long : 112 ≤ tailLength m) :
    let chosen := selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
    argumentBlocks (snapshot (digestCore true chosen) 1#64) = [firstPadBlock m.bytes.data] := by
  let chosen := selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
  let core := digestCore true chosen
  let ptr := s.regs.get .rsp - 192#64
  have native := ordinaryExtraDispatch caller long
  have staged := ordinarySelected caller
  have bytes := ordinarySelectedPadding caller
  have bound : tailLength m < 128 := Nat.mod_lt _ (by decide)
  have keep (j : Nat) (fit : j < 128) :
      (byteView core.mem).read8 (ptr + BitVec.ofNat 64 j) = chosen.mem.read (ptr + BitVec.ofNat 64 j) := by
    have gaps := blockDataGaps (s.regs.get .rsp) ⟨j, fit⟩
    rw [byteView_read]
    exact digestKeepsOther native staged.live staged.stack _ gaps.1 gaps.2
  apply snapshot_one
  have address : (addresses core).data = ptr := native.geometry.data
  rw [address]
  apply firstPad_fromOctets _ _ _ long
  · intro j fits
    have raw := (keep j (fits.trans bound)).trans (bytes.data j fits)
    exact ((congrArg UInt8.ofBitVec raw).trans (UInt8.ofBitVec_toBitVec _)).trans (suffixArrayByte m j fits)
  · exact (keep _ bound).trans bytes.marker
  · intro j after fits
    exact (keep j fits).trans (bytes.zeros j after fits)


theorem clearMemoryEquation (m : Mem) (ptr : Val) (n : Nat) :
    byteView (clearMemory m ptr n) = Crypto.HMACSHA256.ARM64.writeWords (byteView m) ptr (fun _ => 0#64) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [clearMemory, Crypto.HMACSHA256.ARM64.writeWords, byteView_write64, ih]

private theorem clearMemoryOctet (m : Mem) (ptr : Val) (j : Nat) (fits : j < 112) :
    (clearMemory m ptr 14).read (ptr + BitVec.ofNat 64 j) = 0#8 := by
  let i := j / 8
  let k : Fin 8 := ⟨j % 8, Nat.mod_lt _ (by decide)⟩
  have num : 8 * i + k.val = j := by dsimp [i, k]; omega
  have form : ptr + BitVec.ofNat 64 j = ptr + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k.val := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, num]
  rw [← byteView_read, clearMemoryEquation, form,
    Crypto.HMACSHA256.ARM64.writeWords_byte _ _ _ 14 i k (by dsimp [i]; omega) (by decide)]
  exact (show ∀ k : Fin 8, (0#64).extractLsb' (8 * k.val) 8 = 0#8 by decide +kernel) k

private theorem clearLoopOctet (state : Cpu) (index : state.regs.get .rcx = 0#64)
    (live : state.ms = none) (ip : canonical state.rip = true) (j : Nat) (fit : j < 112) :
    (clearPrefix state 14).mem.read (state.regs.get .r12 + BitVec.ofNat 64 j) = 0#8 :=
  (congrArg (fun mem : Mem => mem.read (state.regs.get .r12 + BitVec.ofNat 64 j))
    (clearPrefix_effect state index live ip 14 (by decide)).memory).trans
    (clearMemoryOctet state.mem (state.regs.get .r12) j fit)

private theorem cleared_def (s : Cpu) : cleared s = clearPrefix (clearStart s) 14 := rfl

private theorem relocatedLoopOctet (start out : Cpu) (target : Val)
    (atEnd : out = clearPrefix start 14)
    (dest : start.regs.get .r12 = target) (index : start.regs.get .rcx = 0#64)
    (live : start.ms = none) (ip : canonical start.rip = true) (j : Nat) (fit : j < 112) :
    out.mem.read (target + BitVec.ofNat 64 j) = 0#8 := by
  subst out
  subst target
  exact clearLoopOctet start index live ip j fit

private theorem extraClearOctet {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (long : 112 ≤ tailLength m) (j : Nat) (fit : j < 112) :
    let chosen := selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
    (cleared chosen).mem.read (s.regs.get .rsp - 192#64 + BitVec.ofNat 64 j) = 0#8 := by
  let chosen := selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
  have extra := ordinaryExtraFinal caller long
  exact relocatedLoopOctet (clearStart chosen) (cleared chosen) (s.regs.get .rsp - 192#64)
    (cleared_def chosen) extra.clearBuffer extra.clearEntry.index extra.clearEntry.live extra.clearEntry.canonical j fit

private theorem clearLoopPreserves (state : Cpu) (index : state.regs.get .rcx = 0#64)
    (live : state.ms = none) (ip : canonical state.rip = true) (p : Val)
    (outside : 112 ≤ (p - state.regs.get .r12).toNat) :
    (clearPrefix state 14).mem.read p = state.mem.read p :=
  (congrArg (fun mem : Mem => mem.read p) (clearPrefix_effect state index live ip 14 (by decide)).memory).trans
    (clearKeepsByte state.mem (state.regs.get .r12) p outside 14 (by decide))

private theorem relocatedLoopPreserves (start out : Cpu) (back : Mem) (target : Val)
    (atEnd : out = clearPrefix start 14)
    (dest : start.regs.get .r12 = target) (index : start.regs.get .rcx = 0#64)
    (live : start.ms = none) (ip : canonical start.rip = true)
    (reset : start.mem = back) (p : Val) (outside : 112 ≤ (p - target).toNat) :
    out.mem.read p = back.read p := by
  subst out
  subst target
  subst back
  exact clearLoopPreserves start index live ip p outside

theorem extraClearPreservesByte {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (long : 112 ≤ tailLength m)
    (p : Val) (outside : 112 ≤ (p - (s.regs.get .rsp - 192#64)).toNat) :
    let chosen := selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
    (cleared chosen).mem.read p = (extraReturned chosen).mem.read p := by
  let chosen := selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
  have extra := ordinaryExtraFinal caller long
  exact relocatedLoopPreserves (clearStart chosen) (cleared chosen) (extraReturned chosen).mem
    (s.regs.get .rsp - 192#64) (cleared_def chosen) extra.clearBuffer
    extra.clearEntry.index extra.clearEntry.live extra.clearEntry.canonical extra.clearHasMemory p outside

private theorem widthOctetGap (j : Fin 112) :
    16 ≤ (BitVec.ofNat 64 j.val - 112#64).toNat := by
  revert j
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3600000 in
theorem ordinaryLastBlockBytes {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    let ready := finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
    argumentBlocks (snapshot (lastEntry ready) 1#64) = [lastPadBlock m.bytes.data] := by
  let f := arbitraryFinalEntry s (ordinaryLength m)
  let ready := finalLengthSite f (ordinaryLength m)
  let written := lengthWords ready
  let core := lastEntry ready
  let ptr := s.regs.get .rsp - 192#64
  have before := ordinaryLengthInput caller
  have placed := ordinaryLastDispatch caller
  have count : ready.mem.readSize .q (ready.regs.get .rbx + 64#64) = ordinaryLength m :=
    (congrArg (fun p : Val => ready.mem.readSize .q (p + 64#64)) before.context).trans before.count
  have writtenMemory : byteView written.mem = encodedLengthMemory (byteView ready.mem) (ptr + 112#64) (ordinaryLength m) :=
    (finalLength_memory ready _ before.live count).trans
      (congrArg (fun q => encodedLengthMemory (byteView ready.mem) (q + 112#64) (ordinaryLength m)) before.buffer)
  have len := Crypto.SHA512OneShot.X86_64.lengthRead_effect ready before.live (ordinaryLength m) count
  have live : written.ms = none := (finalLengthStore_effect (finalLengthReady ready) len.live).live
  have stack := (Crypto.SHA512OneShot.X86_64.length_keepsReg ready before.live (ordinaryLength m) count
    .rsp (by decide) (by decide)).trans before.stack
  have coreByte (j : Nat) (fit : j < 128) :
      (byteView core.mem).read8 (ptr + BitVec.ofNat 64 j) =
        (encodedLengthMemory (byteView ready.mem) (ptr + 112#64) (ordinaryLength m)).read8 (ptr + BitVec.ofNat 64 j) := by
    have gaps := blockDataGaps (s.regs.get .rsp) ⟨j, fit⟩
    have unchanged := digestKeepsOther placed.dispatch live stack (ptr + BitVec.ofNat 64 j) gaps.1 gaps.2
    exact ((byteView_read _ _).trans (unchanged.trans (byteView_read _ _).symm)).trans
      (congrArg (fun mem : Arm64.Memory => mem.read8 (ptr + BitVec.ofNat 64 j)) writtenMemory)
  have firstBytes (j : Nat) (fits : j < 112) :
      (byteView core.mem).read8 (ptr + BitVec.ofNat 64 j) = ready.mem.read (ptr + BitVec.ofNat 64 j) := by
    have delta : 16 ≤ (ptr + BitVec.ofNat 64 j - (ptr + 112#64)).toNat := by
      have cancel : ptr + BitVec.ofNat 64 j - (ptr + 112#64) = BitVec.ofNat 64 j - 112#64 := by
        apply BitVec.sub_eq_iff_eq_add.mpr
        calc
          ptr + BitVec.ofNat 64 j = BitVec.ofNat 64 j + ptr := by ac_rfl
          _ = (BitVec.ofNat 64 j - 112#64 + 112#64) + ptr := by rw [BitVec.sub_add_cancel]
          _ = (BitVec.ofNat 64 j - 112#64) + (ptr + 112#64) := by ac_rfl
      rw [cancel]
      exact widthOctetGap ⟨j, fits⟩
    exact (coreByte j (by omega)).trans ((read8_of_cell _ (encodedLength_outside _ _ _ _ delta)).trans (byteView_read _ _))
  have countNat : (ordinaryLength m).toNat = m.bytes.data.size := by
    rw [ordinaryLength, BitVec.toNat_ofNat, Nat.mod_eq_of_lt caller.memory.countFits]
    rfl
  have offset (i : Fin 16) : ptr + BitVec.ofNat 64 (112 + i.val) = ptr + 112#64 + BitVec.ofNat 64 i.val := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have source (j : Nat) (short : tailLength m < 112) (fits : j < 112) :
      (byteView core.mem).read8 (ptr + BitVec.ofNat 64 j) =
        (selected f (ordinaryLength m)).mem.read (ptr + BitVec.ofNat 64 j) := by
    have choose : ready = selected f (ordinaryLength m) :=
      if_pos ((congrArg (· < 112) (ordinaryTailLength caller)).mpr short)
    exact (firstBytes j fits).trans (congrArg (fun u : Cpu => u.mem.read (ptr + BitVec.ofNat 64 j)) choose)
  have padded := ordinarySelectedPadding caller
  apply snapshot_one
  have addr : (addresses core).data = ptr := placed.dispatch.geometry.data
  rw [addr]
  apply lastPad_fromOctets
  · intro short
    refine ⟨?_, (source _ short short).trans padded.marker, ?_⟩
    · intro j fits
      have byte := (source j short (fits.trans short)).trans (padded.data j fits)
      exact ((congrArg UInt8.ofBitVec byte).trans (UInt8.ofBitVec_toBitVec _)).trans (suffixArrayByte m j fits)
    · intro j after fits
      exact (source j short fits).trans (padded.zeros j after (by omega))
  · intro long j fits
    have rest : 112 ≤ tailLength m := long
    have choose : ready = cleared (selected f (ordinaryLength m)) :=
      if_neg ((congrArg (fun n => ¬n < 112) (ordinaryTailLength caller)).mpr (by omega))
    exact (firstBytes j fits).trans ((congrArg (fun u : Cpu => u.mem.read (ptr + BitVec.ofNat 64 j)) choose).trans
      (extraClearOctet caller rest j fits))
  · intro i
    have octet := coreByte (112 + i.val) (by have := i.isLt; omega)
    rw [offset i] at octet
    have value := encodedLength_bytes (byteView ready.mem) (ptr + 112#64) (ordinaryLength m) i
    rw [countNat] at value
    have written := (congrArg (byteView core.mem).read8 (offset i)).trans (octet.trans value)
    exact (congrArg UInt8.ofBitVec written).trans (UInt8.ofBitVec_toBitVec _)

end Crypto.SHA512Blocks.X86_64.Caller
