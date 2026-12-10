import Proofs.BlsG1Uncompress.RISCVInfinityValues

namespace Crypto.BlsG1Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.Poly1305.RISCV64 (CodeGrants PublicFlow reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

structure InfinityEntryPermissions (base : Addr) (s : CPU) : Prop where
  stackWrite : ∀ slot ∈ frameSlots,
    (Access.write (reservedStack s 208 + savedOffset 208 slot) .double).permitted s.mem = true
  headerRead : (Access.read ((execute capture s).reg 9#5) .byte).permitted (execute capture s).mem = true
  scanData : DataGrants tailScan (afterInfinityHeader (entryLoaded s))
  zeroTail : tailValue (afterInfinityHeader (entryLoaded s)).mem
    ((afterInfinityHeader (entryLoaded s)).reg 9#5) = 0#64
  returnPerms : InfinityReturnPermissions base (infinityAfterTail (entryLoaded s))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem infinity_entry_return_paired {base : Addr} (s t : CPU) (pcS : s.pc = base) (pcT : t.pc = base)
    (same : PublicFlow [0#5, 2#5, 10#5, 11#5] s t)
    (headerSame : (execute capture s).mem.read8 (s.reg 10#5) = (execute capture t).mem.read8 (t.reg 10#5))
    (wire : (entryLoaded s).reg 19#5 = 192#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (permsS : InfinityEntryPermissions base s) (permsT : InfinityEntryPermissions base t) :
    ∃ events, events.length ≤ 1200 ∧ Replay base s events (infinityReturned (infinityAfterTail (entryLoaded s))) ∧
      Replay base t events (infinityReturned (infinityAfterTail (entryLoaded t))) ∧
      (infinityReturned (infinityAfterTail (entryLoaded s))).reg 10#5 = 0#64 ∧
      (infinityReturned (infinityAfterTail (entryLoaded t))).reg 10#5 = 0#64 := by
  obtain ⟨a, aLen, frontS, frontT⟩ := entry_paired s t pcS pcT (same.regs 2#5 (by decide))
    (same.regs 10#5 (by decide)) imageS imageT entryS entryT
    permsS.stackWrite permsT.stackWrite permsS.headerRead permsT.headerRead
  obtain ⟨is, es⟩ := frontS.keeps_code imageS entryS
  obtain ⟨it, et⟩ := frontT.keeps_code imageT entryT
  have posS : (entryLoaded s).pc = base + 0x24#64 := by rw [(entry_facts s).pc, pcS]
  have posT : (entryLoaded t).pc = base + 0x24#64 := by rw [(entry_facts t).pc, pcT]
  obtain ⟨b, bLen, backS, backT, statusS, statusT⟩ := infinity_scan_return_paired _ _ posS posT
    (entry_public s t same headerSame) wire is it es et permsS.scanData permsT.scanData
    permsS.zeroTail permsT.zeroTail permsS.returnPerms permsT.returnPerms
  exact ⟨a ++ b, (by simp only [List.length_append]; omega), frontS.append backS, frontT.append backT, statusS, statusT⟩


theorem dispatch_input (s : CPU) :
    (afterInfinityHeader (entryLoaded s)).reg 9#5 = s.reg 10#5 ∧
      (afterInfinityHeader (entryLoaded s)).mem = (execute capture s).mem := by
  have a := route_header .compressed (entryLoaded s)
  have b := route_header .infinity (afterCompressed (entryLoaded s))
  have c := route_header .infinityHeader (afterInfinity (entryLoaded s))
  exact ⟨c.input.trans (b.input.trans (a.input.trans (entry_facts s).input)),
    c.memory.trans (b.memory.trans (a.memory.trans (entry_facts s).memory))⟩

theorem dispatch_zero_of_input (s : CPU) (valid : (captureSavedRegion s).Valid)
    (outside : ∀ i < 48, ¬(captureSavedRegion s).Contains (s.reg 10#5 + BitVec.ofNat 64 i))
    (zero : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes s.mem (s.reg 10#5))) 1 = true) :
    tailValue (afterInfinityHeader (entryLoaded s)).mem
      ((afterInfinityHeader (entryLoaded s)).reg 9#5) = 0#64 := by
  apply (scanned_infinity_bytes _ _).mpr
  rw [(dispatch_input s).1, (dispatch_input s).2]
  have same : Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (execute capture s).mem (s.reg 10#5) =
      Crypto.BlsG1Uncompress.ARM64.readMemoryBytes s.mem (s.reg 10#5) := by
    apply Vector.ext
    intro i fits
    simp only [Crypto.BlsG1Uncompress.ARM64.readMemoryBytes, Vector.getElem_ofFn]
    rw [capture_read_outside s _ valid (outside i fits)]
  rw [same]
  exact zero


structure InfinityEntryAccess (base : Addr) (s : CPU) : Prop where
  stackWrite : ∀ slot ∈ frameSlots,
    (Access.write (reservedStack s 208 + savedOffset 208 slot) .double).permitted s.mem = true
  headerRead : (Access.read ((execute capture s).reg 9#5) .byte).permitted (execute capture s).mem = true
  scanData : DataGrants tailScan (afterInfinityHeader (entryLoaded s))
  returnPerms : InfinityReturnPermissions base (infinityAfterTail (entryLoaded s))
  savedValid : (captureSavedRegion s).Valid
  inputOutside : ∀ i < 48, ¬(captureSavedRegion s).Contains (s.reg 10#5 + BitVec.ofNat 64 i)
  header : s.mem.read8 (s.reg 10#5) = 0xc0#8
  tail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
    (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes s.mem (s.reg 10#5))) 1 = true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem infinity_entry_return_from_input {base : Addr} (s t : CPU) (pcS : s.pc = base) (pcT : t.pc = base)
    (same : PublicFlow [0#5, 2#5, 10#5, 11#5] s t)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (accessS : InfinityEntryAccess base s) (accessT : InfinityEntryAccess base t) :
    ∃ events, events.length ≤ 1200 ∧ Replay base s events (infinityReturned (infinityAfterTail (entryLoaded s))) ∧
      Replay base t events (infinityReturned (infinityAfterTail (entryLoaded t))) ∧
      (infinityReturned (infinityAfterTail (entryLoaded s))).reg 10#5 = 0#64 ∧
      (infinityReturned (infinityAfterTail (entryLoaded t))).reg 10#5 = 0#64 := by
  have outsideS : ¬(captureSavedRegion s).Contains (s.reg 10#5) := by simpa using accessS.inputOutside 0 (by decide)
  have outsideT : ¬(captureSavedRegion t).Contains (t.reg 10#5) := by simpa using accessT.inputOutside 0 (by decide)
  have headers : (execute capture s).mem.read8 (s.reg 10#5) = (execute capture t).mem.read8 (t.reg 10#5) := by
    rw [capture_read_outside s _ accessS.savedValid outsideS, capture_read_outside t _ accessT.savedValid outsideT,
      accessS.header, accessT.header]
  have wire : (entryLoaded s).reg 19#5 = 192#64 := by
    rw [entry_header_of_input s accessS.savedValid outsideS, accessS.header]
    rfl
  have permsS : InfinityEntryPermissions base s := ⟨accessS.stackWrite, accessS.headerRead, accessS.scanData,
    dispatch_zero_of_input s accessS.savedValid accessS.inputOutside accessS.tail, accessS.returnPerms⟩
  have permsT : InfinityEntryPermissions base t := ⟨accessT.stackWrite, accessT.headerRead, accessT.scanData,
    dispatch_zero_of_input t accessT.savedValid accessT.inputOutside accessT.tail, accessT.returnPerms⟩
  exact infinity_entry_return_paired s t pcS pcT same headers wire imageS imageT entryS entryT permsS permsT

end Crypto.BlsG1Uncompress.RISCV64
