import Proofs.AES128GCMAD.RISCVLengthSetup
import Proofs.AES128GCMAD.RISCVInitialValues
import Proofs.ChaCha20.KernelBV
import Proofs.AES128GCMAE.ARMLengthEncoding
import Proofs.AES128GHASH.RISCV64.WriteBack

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.Baseline
open Crypto.AES128GCMAE.RISCV64 (wrapperStack)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.HMACSHA256 (regionSlice_subset)
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell)
open Crypto.AES128GCMAE.ARM64 (blockAt length_bits)
open AES128GHASH.RV64 (encodedOctet store_octets_effect)
open Crypto.Reference (gcmLengths)
open EthLib.Base.ByteOrder (toBE toBE_mod)

private theorem octet_value (word : Addr) (i : Fin 8) :
    UInt8.ofBitVec (encodedOctet word i.val) = (toBE 8 word.toNat)[i.val] := by
  rw [← Crypto.AES128CTR.bigEndianWord_byte word i]
  congr 1
  rw [Crypto.ARM64.Imported.rev64_byte]
  unfold encodedOctet
  rw [BitVec.setWidth_ushiftRight_eq_extractLsb]
  have bounds := i.isLt
  rw [show 56 - 8 * i.val = 8 * (7 - i.val) by omega]

private theorem bit_length_byte (n : Nat) (i : Fin 8) :
    UInt8.ofBitVec (encodedOctet (BitVec.ofNat 64 (8 * n)) i.val) = (toBE 8 (8 * n))[i.val] := by
  rw [octet_value]
  have word : toBE 8 (BitVec.ofNat 64 (8 * n)).toNat = toBE 8 (8 * n) := by
    rw [BitVec.toNat_ofNat]
    exact toBE_mod _ _
  exact congrArg (fun v : Vector UInt8 8 => v[i.val]) word

private theorem left_store_geometry {base : Addr} (call : Invocation base) :
    (workSlot call.cpu 784 8).Valid ∧ (workSlot call.cpu 792 8).Valid :=
  ⟨(work_slot_geometry call 784 8 (by decide)).1, (work_slot_geometry call 792 8 (by decide)).1⟩

set_option maxRecDepth 11000 in
theorem length_words {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (sp : s.reg 2#5 = wrapperStack call.cpu) (work : WorkRegisters call s) :
    blockAt (lengthBody s).mem (wrapperStack call.cpu + 784#64) =
      gcmLengths call.associated.bytes.size (call.sealed.bytes.size - 16) := by
  let values := runDecoded lengthValues s
  let first := runDecoded associatedLengthCode values
  have found := (aad_encoding_kept call path).count
  change s.mem.read64 (call.cpu.reg 13#5 + 16#64) = BitVec.ofNat 64 call.associated.bytes.size at found
  have valuesProps := length_values_effect s
  have bytesA : values.reg 5#5 = BitVec.ofNat 64 (8 * call.associated.bytes.size) := by
    rw [show values.reg 5#5 = _ from valuesProps.associated, work.arguments.associated, found, length_bits]
  have count : s.reg 22#5 = BitVec.ofNat 64 (call.sealed.bytes.size - 16) := by
    have h := work.count
    rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have bytesC : first.reg 6#5 = BitVec.ofNat 64 (8 * (call.sealed.bytes.size - 16)) := by
    have preserved : first.reg 6#5 = values.reg 6#5 := keeps_octet_register values 5 0 8 6 (by decide)
    exact preserved.trans (valuesProps.ciphertext.trans (by rw [count, length_bits]))
  have a := store_octets_effect values 5#5 7#5 31#5 0 8 (by decide) (by decide) (by decide) (by decide)
  have c := store_octets_effect first 6#5 7#5 31#5 8 8 (by decide) (by decide) (by decide) (by decide)
  have targetA : values.reg 7#5 = wrapperStack call.cpu + 784#64 :=
    valuesProps.address.trans (congrArg (· + 784#64) sp)
  have targetC : first.reg 7#5 = wrapperStack call.cpu + 784#64 := a.pointer.trans targetA
  apply Vector.ext
  intro i inside
  simp only [blockAt, Vector.getElem_ofFn, gcmLengths]
  by_cases lo : i < 8
  · rw [Vector.getElem_append_left lo]
    let p := wrapperStack call.cpu + 784#64 + BitVec.ofNat 64 i
    have here := workspace_offset call 784 8 i (by decide) lo
    have away : ¬(workSlot call.cpu 792 8).Contains p := by
      intro hit
      exact workspace_disjoint call 784 8 792 8 (by decide) (by decide) p ⟨here, hit⟩
    have whereAt := caller_outside_delta _ (left_store_geometry call).2 p away
    have stable : (lengthBody s).mem.cells p = first.mem.cells p := by
      apply c.frame
      change 8 ≤ (p - (first.reg 7#5 + 8#64)).toNat
      simpa only [targetC, BitVec.add_assoc, BitVec.reduceAdd] using whereAt
    have aByte : first.mem.read8 p = encodedOctet (BitVec.ofNat 64 (8 * call.associated.bytes.size)) i := by
      have data := a.bytes i lo
      change first.mem.read8 (values.reg 7#5 + 0#64 + BitVec.ofNat 64 i) = _ at data
      simpa only [targetA, BitVec.add_zero, bytesA] using data
    change UInt8.ofBitVec ((lengthBody s).mem.read8 p) = _
    rw [read8_of_cell p stable, aByte]
    exact bit_length_byte _ ⟨i, lo⟩
  · rw [Vector.getElem_append_right inside (by omega : 8 ≤ i)]
    have j : i - 8 < 8 := by omega
    have read := c.bytes (i - 8) j
    change (lengthBody s).mem.read8
      (first.reg 7#5 + BitVec.ofNat 64 8 + BitVec.ofNat 64 (i - 8)) = encodedOctet (first.reg 6#5) (i - 8) at read
    rw [targetC, bytesC, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at read
    rw [show (lengthBody s).mem.read8 _ = _ from read]
    exact bit_length_byte _ ⟨i - 8, j⟩

private theorem length_frame_from_stores {base : Addr} (call : Invocation base) {s values first last : CPU}
    (memory : values.mem = s.mem) (targetA : values.reg 7#5 = wrapperStack call.cpu + 784#64)
    (targetC : first.reg 7#5 = wrapperStack call.cpu + 784#64)
    (a : AES128GHASH.RV64.StoredOctets values first 5 7 0 8)
    (c : AES128GHASH.RV64.StoredOctets first last 6 7 8 8)
    (p : Addr) (away : ¬(workSlot call.cpu 784 16).Contains p) : last.mem.cells p = s.mem.cells p := by
  have off (start : Nat) (lo : 784 ≤ start) (hi : start + 8 ≤ 800) : ¬(workSlot call.cpu start 8).Contains p := by
    rw [work_slot_position] at away ⊢
    exact fun hit => away (regionSlice_subset _ (672 + start) 8 1456 16 call.stackAccess.valid (by omega)
      (by omega) (by change 1456 + 16 ≤ 1600; decide) p hit)
  have awayA := caller_outside_delta _ (left_store_geometry call).1 p (off 784 (by decide) (by decide))
  have awayC := caller_outside_delta _ (left_store_geometry call).2 p (off 792 (by decide) (by decide))
  have keepA := a.frame p (by change 8 ≤ (p - (values.reg 7#5 + 0#64)).toNat; rw [targetA, BitVec.add_zero]; exact awayA)
  have keepC := c.frame p (by
    change 8 ≤ (p - (first.reg 7#5 + 8#64)).toNat
    simpa only [targetC, BitVec.add_assoc, BitVec.reduceAdd] using awayC)
  exact keepC.trans (keepA.trans (congrArg (fun m : Arm64.Memory => m.cells p) memory))

set_option maxRecDepth 11000 in
theorem length_body_frame {base : Addr} (call : Invocation base) {s : CPU}
    (sp : s.reg 2#5 = wrapperStack call.cpu) (p : Addr) (away : ¬(workSlot call.cpu 784 16).Contains p) :
    (lengthBody s).mem.cells p = s.mem.cells p := by
  let values := runDecoded lengthValues s
  let first := runDecoded associatedLengthCode values
  have assigned := length_values_effect s
  have a : AES128GHASH.RV64.StoredOctets values first 5 7 0 8 :=
    store_octets_effect values 5#5 7#5 31#5 0 8 (by decide) (by decide) (by decide) (by decide)
  have c : AES128GHASH.RV64.StoredOctets first (lengthBody s) 6 7 8 8 :=
    store_octets_effect first 6#5 7#5 31#5 8 8 (by decide) (by decide) (by decide) (by decide)
  have targetA : values.reg 7#5 = wrapperStack call.cpu + 784#64 := assigned.address.trans (congrArg (· + 784#64) sp)
  have targetC : first.reg 7#5 = wrapperStack call.cpu + 784#64 := a.pointer.trans targetA
  exact length_frame_from_stores call assigned.memory targetA targetC a c p away

end Crypto.AES128GCMAD.RISCV64
