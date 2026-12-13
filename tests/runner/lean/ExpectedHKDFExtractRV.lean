import Proofs.HKDFSHA256.RISCV64ExtractSailEqual
import Proofs.HKDFSHA256.Reference
import Proofs.HMACSHA256.EntryReference

namespace Crypto.HKDFSHA256.RISCV64.hkdf_extract_profile

open Crypto.RISCV64 Crypto.RISCV64.SailPort Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (memoryBytes32)
open Crypto.HMACSHA256.RISCV64
open Crypto.HMACSHA256 (EncodedByteList stackRegion_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

example : Stateless.Equal sailRequirements := sail_equal

example {base} (c : SailInvocation base) (i : Fin c.input.bytes.size) (j : Fin c.message.bytes.size) :
    c.state.mem.read64 (c.state.reg 10#5) = BitVec.ofNat 64 c.input.size ∧
    c.state.mem.read64 (c.state.reg 10#5 + 8#64) = BitVec.ofNat 64 c.input.offset ∧
    c.state.mem.read64 (c.state.reg 10#5 + 16#64) = BitVec.ofNat 64 c.input.bytes.size ∧
    c.state.mem.read8 (c.state.reg 10#5 + BitVec.ofNat 64 (c.input.offset + i.val)) =
      c.input.bytes[i.val]!.toBitVec ∧
    c.state.mem.read64 (c.state.reg 11#5) = BitVec.ofNat 64 c.message.size ∧
    c.state.mem.read64 (c.state.reg 11#5 + 8#64) = BitVec.ofNat 64 c.message.offset ∧
    c.state.mem.read64 (c.state.reg 11#5 + 16#64) = BitVec.ofNat 64 c.message.bytes.size ∧
    c.state.mem.read8 (c.state.reg 11#5 + BitVec.ofNat 64 (c.message.offset + j.val)) =
      c.message.bytes[j.val]!.toBitVec ∧
    c.input.size ≤ c.keyExtent ∧ c.message.size ≤ c.messageExtent ∧
    c.input.bytes.size < 2^61 ∧ c.message.bytes.size < 2^61 - 64 ∧
    c.state.mem.read64 (c.state.reg 12#5) = BitVec.ofNat 64 c.capacity := by
  let s := c.state
  let entered := extractCallee base s
  have valid : (extractFrame s).Valid := stackRegion_valid _ _
    (Nat.le_trans (by decide : 16 ≤ 912) c.caller.stackAvailable)
  have eq p (off : ¬ (extractFrame s).Contains p) : s.mem.cells p = entered.mem.cells p :=
    (extractSaved_frame (base := base) valid off).symm
  have key := c.caller.callee.keyEncoded.preserved c.caller.callee.keyLayout c.caller.callee.keyFits
    c.caller.callee.resources.keyValid (fun p h => eq p (fun off => c.caller.saltAway p ⟨off, h⟩))
  have message := c.caller.callee.messageEncoded.preserved c.caller.callee.messageLayout c.caller.callee.messageFits
    c.caller.callee.resources.messageValid (fun p h => eq p (fun off => c.caller.ikmAway p ⟨off, h⟩))
  have source : entered.reg 10#5 = s.reg 10#5 := extractCallee_reg base s _ (by decide) (by decide) (by decide)
  have data : entered.reg 11#5 = s.reg 11#5 := extractCallee_reg base s _ (by decide) (by decide) (by decide)
  have scratch : entered.reg 12#5 = s.reg 12#5 := extractCallee_reg base s _ (by decide) (by decide) (by decide)
  rw [source] at key
  rw [data] at message
  have capacity : s.mem.read64 (entered.reg 12#5) = BitVec.ofNat 64 c.capacity := by
    rw [← c.caller.callee.capacityAt]
    apply read64_eq_of_cells
    intro i
    have fits : i.val < c.capacity := i.isLt.trans_le c.caller.callee.capacityMin
    exact eq _ (fun off => c.caller.scratchAway _ ⟨off,
      caller_region_contains_offset (entryScratch entered c.capacity) c.caller.callee.resources.scratchValid i.val fits⟩)
  rw [scratch] at capacity
  exact ⟨key.size, key.offset, key.count, key.bytes i, message.size, message.offset, message.count,
    message.bytes j, c.caller.callee.keyFits, c.caller.callee.messageFits, c.caller.callee.keyLength,
    c.caller.callee.messageLength, capacity⟩

example {base} (c : SailInvocation base) :
    912 ≤ (c.state.reg 2#5).toNat ∧ (c.state.reg 10#5).toNat % 8 = 0 ∧
    (c.state.reg 11#5).toNat % 8 = 0 ∧ (c.state.reg 12#5).toNat % 8 = 0 ∧ (c.state.reg 13#5).toNat % 8 = 0 := by
  let s := c.state
  let entered := extractCallee base s
  have arg (r : Reg) (nz : r ≠ 0#5) (link : r ≠ 1#5) (sp : r ≠ 2#5) :
      entered.reg r = s.reg r := extractCallee_reg base s r nz link sp
  exact ⟨c.caller.stackAvailable,
    (arg 10#5 (by decide) (by decide) (by decide)) ▸ c.caller.callee.resources.keyAligned,
    (arg 11#5 (by decide) (by decide) (by decide)) ▸ c.caller.callee.resources.messageAligned,
    (arg 12#5 (by decide) (by decide) (by decide)) ▸ c.caller.callee.resources.scratchAligned,
    (arg 13#5 (by decide) (by decide) (by decide)) ▸ c.caller.callee.resources.macAligned⟩

example {base} (c : SailInvocation base) (d : SailInvocation base) (same : SamePublic c d)
    (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat) :
    ∃ outC outD finalC finalD trace,
      c.Execution envC tickC outC finalC trace ∧ d.Execution envD tickD outD finalD trace ∧
      c.Result outC finalC ∧ d.Result outD finalD ∧ outC.pc = outD.pc :=
  sail_equal.publicControlAndAddresses c d same envC envD tickC tickD

example {base} (c : SailInvocation base) :
    ∃ steps : Nat, steps ≤ 6 + (if c.capacity < 96 + c.message.bytes.size then 40 else
      170 + keyStepBound c.input.bytes.size + 8 * (c.message.bytes.size / 8) + 7 * (c.message.bytes.size % 8) +
        callSteps (64 + c.message.bytes.size) + callSteps 96) ∧
      ∀ (d : SailInvocation base) (_ : SamePublic c d) (env : d.Environment) (tick : Nat),
        ∃ out machine trace, d.Execution env tick out machine trace ∧ trace.length = steps :=
  by simpa [entryStepBound, Nat.add_comm] using sail_equal.instructionTiming.2 c

example {base} (c : SailInvocation base) (env : c.Environment) (tick : Nat) :
    ∃ out machine trace, c.Execution env tick out machine trace ∧
      trace.getLast? = some [.fetch (routineAddress base extract + 12#64) 2] ∧
      out.reg 2#5 = c.state.reg 2#5 ∧ out.pc = c.state.reg 1#5 ∧
      (∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = c.state.reg r) ∧
      (∀ i : Fin 13, out.reg (frameSlot i.val).register = c.state.reg (frameSlot i.val).register) ∧
      StateAgrees machine out ∧ SystemRegistersAgree c.machine machine ∧
      (c.capacity < 96 + c.message.bytes.size → out.reg 10#5 = 1#64 ∧
        ∀ p, c.scope.protected p → ¬ (extractFrame c.state).Contains p →
          ¬ (entryFrame (extractCallee base c.state)).Contains p → out.mem.cells p = c.state.mem.cells p) ∧
      (96 + c.message.bytes.size ≤ c.capacity → out.reg 10#5 = 0#64 ∧
        memoryBytes32 out.mem (c.state.reg 13#5) =
          (EthLib.Cryptography.Hash.Hmac.hmac32 c.input.bytes c.message.bytes).map UInt8.toBitVec ∧
        EthLib.Base.packBytes (EthLib.Cryptography.Hash.Hmac.hmac32 c.input.bytes c.message.bytes) =
          EthLib.Cryptography.Hash.Hkdf.extract c.input.bytes c.message.bytes ∧
        EncodedByteList out.mem (c.state.reg 12#5 + 8#64) (hmacInner c.message (hmacKey c.input) c.capacity) ∧
        (∀ p, c.scope.protected p → ¬ (extractFrame c.state).Contains p →
          ¬ (entryWorkspace (extractCallee base c.state)).Contains p →
          ¬ (⟨c.state.reg 12#5 + 8#64, 88 + c.message.bytes.size⟩ : Region).Contains p →
          ¬ (entryMac c.state).Contains p → out.mem.cells p = c.state.mem.cells p)) ∧
      c.Result out machine := by
  obtain ⟨out, machine, trace, run, result⟩ := sail_equal.concurrentExecution c env tick
  obtain ⟨small, full⟩ := hmacSha256_entry_reference c.input c.message c.capacity
  refine ⟨out, machine, trace, run, run.2.2.2, result.1.sp, result.1.link, result.2.2.2,
    result.1.saved, result.2.1, result.2.2.1, ?_, ?_, result⟩
  · intro h
    exact ⟨by rw [result.1.status, hkdfExtract, (small h).2], result.1.smallFrame h⟩
  · intro h
    exact ⟨by rw [result.1.status, hkdfExtract, (full h).2], result.1.mac h, hkdfExtract_ethlib _ _, result.1.scratch h, result.1.frame h⟩

#print axioms sail_equal

end Crypto.HKDFSHA256.RISCV64.hkdf_extract_profile
