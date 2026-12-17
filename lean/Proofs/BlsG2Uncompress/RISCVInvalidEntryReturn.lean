import Proofs.BlsG2Uncompress.Parser
import Proofs.BlsG2Uncompress.RISCVInvalidTailReturn

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.Poly1305.RISCV64 (CodeGrants PublicFlow reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

theorem dispatch_nonzero_of_input (s : CPU) (valid : (captureSavedRegion s).Valid)
    (outside : ∀ i < 96, ¬(captureSavedRegion s).Contains (s.reg 10#5 + BitVec.ofNat 64 i))
    (bad : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG2Uncompress.ARM64.readMemoryBytes s.mem (s.reg 10#5))) 1 ≠ true) :
    tailValue (afterInfinityHeader (entryLoaded s)).mem
      ((afterInfinityHeader (entryLoaded s)).reg 9#5) ≠ 0#64 := by
  intro zero
  apply bad
  have h := (scanned_infinity_bytes _ _).mp zero
  rw [(dispatch_input s).1, (dispatch_input s).2] at h
  have same : Crypto.BlsG2Uncompress.ARM64.readMemoryBytes (execute capture s).mem (s.reg 10#5) =
      Crypto.BlsG2Uncompress.ARM64.readMemoryBytes s.mem (s.reg 10#5) := by
    apply Vector.ext
    intro i fits
    simp only [Crypto.BlsG2Uncompress.ARM64.readMemoryBytes, Vector.getElem_ofFn]
    rw [capture_read_outside s _ valid (outside i fits)]
  rw [same] at h
  exact h

structure InvalidEntryAccess (s : CPU) : Prop where
  stackWrite : ∀ slot ∈ frameSlots,
    (Access.write (reservedStack s 400 + savedOffset 400 slot) .double).permitted s.mem = true
  headerRead : (Access.read ((execute capture s).reg 9#5) .byte).permitted (execute capture s).mem = true
  scanData : DataGrants tailScan (afterInfinityHeader (entryLoaded s))
  reads : ∀ slot ∈ frameSlots, (Access.read ((infinityAfterTail (entryLoaded s)).reg 2#5 + savedOffset 400 slot) .double).permitted (infinityAfterTail (entryLoaded s)).mem = true
  savedValid : (captureSavedRegion s).Valid
  inputOutside : ∀ i < 96, ¬(captureSavedRegion s).Contains (s.reg 10#5 + BitVec.ofNat 64 i)
  header : s.mem.read8 (s.reg 10#5) = 0xc0#8
  badTail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
    (Crypto.BlsG2Uncompress.ARM64.readMemoryBytes s.mem (s.reg 10#5))) 1 ≠ true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem invalid_entry_return_from_input {base : Addr} (s t : CPU) (pcS : s.pc = base) (pcT : t.pc = base)
    (same : PublicFlow [0#5, 2#5, 10#5, 11#5] s t)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (accessS : InvalidEntryAccess s) (accessT : InvalidEntryAccess t) :
    ∃ events, events.length ≤ 800 ∧ Replay base s events (invalidTailReturned (entryLoaded s)) ∧
      Replay base t events (invalidTailReturned (entryLoaded t)) ∧
      (invalidTailReturned (entryLoaded s)).reg 10#5 = 10#64 ∧
      (invalidTailReturned (entryLoaded t)).reg 10#5 = 10#64 := by
  have outsideS : ¬(captureSavedRegion s).Contains (s.reg 10#5) := by simpa using accessS.inputOutside 0 (by decide)
  have outsideT : ¬(captureSavedRegion t).Contains (t.reg 10#5) := by simpa using accessT.inputOutside 0 (by decide)
  have headers : (execute capture s).mem.read8 (s.reg 10#5) = (execute capture t).mem.read8 (t.reg 10#5) := by
    rw [capture_read_outside s _ accessS.savedValid outsideS, capture_read_outside t _ accessT.savedValid outsideT,
      accessS.header, accessT.header]
  have wire : (entryLoaded s).reg 19#5 = 192#64 := by
    rw [entry_header_of_input s accessS.savedValid outsideS, accessS.header]
    rfl
  obtain ⟨a, aLen, frontS, frontT⟩ := entry_paired s t pcS pcT (same.regs 2#5 (by decide))
    (same.regs 10#5 (by decide)) imageS imageT entryS entryT
    accessS.stackWrite accessT.stackWrite accessS.headerRead accessT.headerRead
  obtain ⟨is, es⟩ := frontS.keeps_code imageS entryS
  obtain ⟨it, et⟩ := frontT.keeps_code imageT entryT
  have posS : (entryLoaded s).pc = base + 0x24#64 := by rw [(entry_facts s).pc, pcS]
  have posT : (entryLoaded t).pc = base + 0x24#64 := by rw [(entry_facts t).pc, pcT]
  obtain ⟨b, bLen, backS, backT, statusS, statusT⟩ := invalid_tail_return_paired _ _ posS posT
    (entry_public s t same headers) wire is it es et accessS.scanData accessT.scanData
    (dispatch_nonzero_of_input s accessS.savedValid accessS.inputOutside accessS.badTail)
    (dispatch_nonzero_of_input t accessT.savedValid accessT.inputOutside accessT.badTail) accessS.reads accessT.reads
  exact ⟨a ++ b, (by simp only [List.length_append]; omega), frontS.append backS, frontT.append backT, statusS, statusT⟩

theorem invalid_infinity_reference (input : Vector UInt8 96)
    (head : input[0] = 0xc0)
    (tail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes input) 1 ≠ true) :
    Crypto.BlsG2Uncompress.reference input = none := by
  have compressed : input[0] &&& 0x80 ≠ 0 := by rw [head]; decide
  have infinity : input[0] &&& 0x40 ≠ 0 := by rw [head]; decide
  rw [Crypto.BlsG2Uncompress.infinity input compressed infinity]
  simp [tail]

theorem invalid_input_reference (s : CPU) (access : InvalidEntryAccess s) :
    Crypto.BlsG2Uncompress.reference
      (Crypto.BlsG2Uncompress.ARM64.readMemoryBytes s.mem (s.reg 10#5)) = none := by
  apply invalid_infinity_reference _ _ access.badTail
  simp only [Crypto.BlsG2Uncompress.ARM64.readMemoryBytes, Vector.getElem_ofFn, BitVec.add_zero]
  rw [access.header]
  rfl

#print axioms dispatch_nonzero_of_input
#print axioms invalid_entry_return_from_input
#print axioms invalid_infinity_reference
#print axioms invalid_input_reference

end Crypto.BlsG2Uncompress.RISCV64
