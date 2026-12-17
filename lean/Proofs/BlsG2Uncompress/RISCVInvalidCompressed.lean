import Proofs.BlsG2Uncompress.RISCVInvalidEntryReturn

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

theorem wire_compressed (header : BitVec 8) :
    (header.zeroExtend 64 &&& 128#64 ≠ 0#64) ↔ (UInt8.ofBitVec header &&& 0x80 ≠ 0) := by
  have law : ∀ n : Fin 256,
      ((BitVec.ofNat 8 n.val).zeroExtend 64 &&& 128#64 ≠ 0#64) ↔
      (UInt8.ofBitVec (BitVec.ofNat 8 n.val) &&& 0x80 ≠ 0) := by decide +kernel
  simpa using law header.toFin

theorem wire_finite (header : BitVec 8) :
    (header.zeroExtend 64 &&& 64#64 = 0#64) ↔ (UInt8.ofBitVec header &&& 0x40 = 0) := by
  have law : ∀ n : Fin 256,
      ((BitVec.ofNat 8 n.val).zeroExtend 64 &&& 64#64 = 0#64) ↔
      (UInt8.ofBitVec (BitVec.ofNat 8 n.val) &&& 0x40 = 0) := by decide +kernel
  simpa using law header.toFin

theorem wire_sign (header : BitVec 8) :
    ((header.zeroExtend 64 >>> (5 : Nat)) &&& 1#64) =
      BitVec.ofNat 64 (decide (UInt8.ofBitVec header &&& 0x20 ≠ 0)).toNat := by
  have law : ∀ n : Fin 256,
      (((BitVec.ofNat 8 n.val).zeroExtend 64 >>> (5 : Nat)) &&& 1#64) =
        BitVec.ofNat 64 (decide (UInt8.ofBitVec (BitVec.ofNat 8 n.val) &&& 0x20 ≠ 0)).toNat := by
    decide +kernel
  simpa using law header.toFin

theorem wire_infinity_header (header : BitVec 8) :
    UInt8.ofBitVec header = 0xc0 → header.zeroExtend 64 = 192#64 := by
  have law : ∀ n : Fin 256, UInt8.ofBitVec (BitVec.ofNat 8 n.val) = 0xc0 →
      (BitVec.ofNat 8 n.val).zeroExtend 64 = 192#64 := by decide +kernel
  simpa using law header.toFin

def invalidCompressedReturned (s : CPU) : CPU := returned false (afterCompressed s)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem invalid_compressed_return_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x24#64) (pcT : t.pc = base + 0x24#64)
    (same : PublicFlow [0#5, 2#5, 9#5, 18#5, 19#5] s t)
    (bad : s.reg 19#5 &&& 128#64 = 0#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (readsS : ∀ slot ∈ frameSlots, (Access.read ((afterCompressed s).reg 2#5 + savedOffset 400 slot) .double).permitted (afterCompressed s).mem = true)
    (readsT : ∀ slot ∈ frameSlots, (Access.read ((afterCompressed t).reg 2#5 + savedOffset 400 slot) .double).permitted (afterCompressed t).mem = true) :
    ∃ events, events.length ≤ 200 ∧ Replay base s events (invalidCompressedReturned s) ∧ Replay base t events (invalidCompressedReturned t) ∧
      (invalidCompressedReturned s).reg 10#5 = 10#64 ∧ (invalidCompressedReturned t).reg 10#5 = 10#64 := by
  have header := same.regs 19#5 (by decide)
  have takes : HeaderTest.compressed.taken (s.reg 19#5) := bad
  have taket : HeaderTest.compressed.taken (t.reg 19#5) := by rw [← header]; exact takes
  obtain ⟨a, aLen, frontS, frontT, _⟩ := header_paired .compressed s t pcS pcT header imageS imageT entryS entryT
  obtain ⟨is, es⟩ := frontS.keeps_code imageS entryS
  obtain ⟨it, et⟩ := frontT.keeps_code imageT entryT
  have endS : (afterCompressed s).pc = base + 0x20e#64 := by
    change (execute HeaderTest.compressed.code s).pc = _
    rw [(route_header .compressed s).pc, if_pos takes, pcS, BitVec.add_assoc]; rfl
  have endT : (afterCompressed t).pc = base + 0x20e#64 := by
    change (execute HeaderTest.compressed.code t).pc = _
    rw [(route_header .compressed t).pc, if_pos taket, pcT, BitVec.add_assoc]; rfl
  have stack : (afterCompressed s).reg 2#5 = (afterCompressed t).reg 2#5 :=
    (route_header .compressed s).stack.trans ((same.regs 2#5 (by decide)).trans (route_header .compressed t).stack.symm)
  obtain ⟨b, bLen, backS, backT⟩ := finish_paired false _ _ endS endT stack is it es et readsS readsT
  exact ⟨a ++ b, (by simp only [List.length_append]; omega), frontS.append backS, frontT.append backT, (returned_effect false _).1, (returned_effect false _).1⟩

structure InvalidCompressedAccess (s : CPU) : Prop where
  stackWrite : ∀ slot ∈ frameSlots,
    (Access.write (Crypto.Poly1305.RISCV64.reservedStack s 400 + savedOffset 400 slot) .double).permitted s.mem = true
  headerRead : (Access.read ((execute capture s).reg 9#5) .byte).permitted (execute capture s).mem = true
  reads : ∀ slot ∈ frameSlots, (Access.read ((afterCompressed (entryLoaded s)).reg 2#5 + savedOffset 400 slot) .double).permitted (afterCompressed (entryLoaded s)).mem = true
  savedValid : (captureSavedRegion s).Valid
  inputOutside : ¬(captureSavedRegion s).Contains (s.reg 10#5)
  bad : (s.mem.read8 (s.reg 10#5)).zeroExtend 64 &&& 128#64 = 0#64

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem invalid_compressed_entry_return {base : Addr} (s t : CPU)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (same : PublicFlow [0#5, 2#5, 10#5, 11#5] s t)
    (header : s.mem.read8 (s.reg 10#5) = t.mem.read8 (t.reg 10#5))
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (accessS : InvalidCompressedAccess s) (accessT : InvalidCompressedAccess t) :
    ∃ events, events.length ≤ 400 ∧ Replay base s events (invalidCompressedReturned (entryLoaded s)) ∧
      Replay base t events (invalidCompressedReturned (entryLoaded t)) ∧
      (invalidCompressedReturned (entryLoaded s)).reg 10#5 = 10#64 ∧
      (invalidCompressedReturned (entryLoaded t)).reg 10#5 = 10#64 := by
  have headers : (execute capture s).mem.read8 (s.reg 10#5) = (execute capture t).mem.read8 (t.reg 10#5) := by
    rw [capture_read_outside s _ accessS.savedValid accessS.inputOutside,
      capture_read_outside t _ accessT.savedValid accessT.inputOutside, header]
  have bad : (entryLoaded s).reg 19#5 &&& 128#64 = 0#64 := by
    rw [entry_header_of_input s accessS.savedValid accessS.inputOutside]
    exact accessS.bad
  obtain ⟨a, aLen, frontS, frontT⟩ := entry_paired s t pcS pcT (same.regs 2#5 (by decide))
    (same.regs 10#5 (by decide)) imageS imageT entryS entryT
    accessS.stackWrite accessT.stackWrite accessS.headerRead accessT.headerRead
  obtain ⟨is, es⟩ := frontS.keeps_code imageS entryS
  obtain ⟨it, et⟩ := frontT.keeps_code imageT entryT
  have posS : (entryLoaded s).pc = base + 0x24#64 := by rw [(entry_facts s).pc, pcS]
  have posT : (entryLoaded t).pc = base + 0x24#64 := by rw [(entry_facts t).pc, pcT]
  obtain ⟨b, bLen, backS, backT, statusS, statusT⟩ := invalid_compressed_return_paired _ _ posS posT
    (entry_public s t same headers) bad is it es et accessS.reads accessT.reads
  exact ⟨a ++ b, (by simp only [List.length_append]; omega), frontS.append backS, frontT.append backT, statusS, statusT⟩

theorem invalid_compressed_reference (input : Vector UInt8 96) (bad : input[0] &&& 0x80 = 0) :
    Crypto.BlsG2Uncompress.reference input = none :=
  Crypto.BlsG2Uncompress.uncompressed input bad

theorem invalid_compressed_input_reference (s : CPU) (access : InvalidCompressedAccess s) :
    Crypto.BlsG2Uncompress.reference
      (Crypto.BlsG2Uncompress.ARM64.readMemoryBytes s.mem (s.reg 10#5)) = none := by
  apply invalid_compressed_reference
  simp only [Crypto.BlsG2Uncompress.ARM64.readMemoryBytes, Vector.getElem_ofFn, BitVec.add_zero]
  have law := wire_compressed (s.mem.read8 (s.reg 10#5))
  by_contra h
  exact law.mpr h access.bad


#print axioms wire_compressed
#print axioms wire_finite
#print axioms wire_sign
#print axioms wire_infinity_header
#print axioms invalid_compressed_return_paired
#print axioms invalid_compressed_entry_return
#print axioms invalid_compressed_reference
#print axioms invalid_compressed_input_reference

end Crypto.BlsG2Uncompress.RISCV64
