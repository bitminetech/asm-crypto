import Proofs.HMACSHA256.ARM64LongKey
import Proofs.HMACSHA256.KeyProfileCalls
import Proofs.ARM64.SHACaller

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open KeyProfile

def relocatedKeyTarget (os : System) (accelerated : Bool) (keyBase : Addr) : Addr :=
  keyBase + BitVec.ofInt 64 (armSHAOffset os accelerated)

def relocatedKeyCall (os : System) (accelerated : Bool) (keyBase : Addr)
    (s : Arm64.State) : Arm64.State :=
  (s.writeReg64 .lr (s.pc + 4#64)).setPC (relocatedKeyTarget os accelerated keyBase)

theorem relocated_key_call (os : System) (accelerated : Bool) (keyBase : Addr) (s : Arm64.State)
    (pc : s.pc = keyBase + 0x74#64) :
    runRange (armKey os accelerated) 0x74 1 s =
      some (relocatedKeyCall os accelerated keyBase s) := by
  have decoded : decodeRange (armKey os accelerated) 0x74 1 =
      some [.bl (BitVec.ofInt 64 (armSHAOffset os accelerated - 0x74))] := by
    cases os <;> cases accelerated <;> decide +kernel
  unfold runRange
  rw [decoded]
  simp only [Option.map_some, runDecoded, Arm64.execInstWithSvc, relocatedKeyCall, relocatedKeyTarget, pc,
    BitVec.add_assoc]
  cases os <;> cases accelerated <;> rfl

/-- The relocated BL and actual SHA-extension callee fill all 64 bytes after
the helper's clear. This lemma starts at the nested call boundary. -/
theorem accelerated_key_after_clear (os : System) (keyBase : Addr)
    (s : Crypto.ARM64.CallFrame.State) (input : ByteList) (extent : Nat)
    (authority : Authority) (pc : s.cpu.pc = keyBase + 0x74#64) (long : 64 < input.bytes.size)
    (shaEntry : Crypto.ARM64.SHA.CallerEntry (relocatedKeyTarget os true keyBase)
      (relocatedKeyCall os true keyBase s.cpu) input extent authority)
    (zeros : ∀ i : Fin 64, 32 ≤ i.val →
      s.cpu.mem.read8 (s.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val) = 0#8)
    (outsideStack : ∀ i : Fin 64, 32 ≤ i.val →
      128 ≤ (s.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val -
        Crypto.ARM64.SHA.stackBuffer (relocatedKeyCall os true keyBase s.cpu)).toNat) :
    let target := relocatedKeyTarget os true keyBase
    let entered : Crypto.ARM64.CallFrame.State := ⟨relocatedKeyCall os true keyBase s.cpu, s.fpcr⟩
    ∃ out events,
      runRange (armKey os true) 0x74 1 s.cpu = some entered.cpu ∧
      Crypto.ARM64.SHA.runFramed target events.length entered = some (out, events) ∧
      Crypto.ARM64.SHA.ObservedSteps target entered.cpu out.cpu events true ∧
      Crypto.ARM64.SHA.NativeResult entered.cpu out.cpu input.bytes ∧
      out.fpcr = s.fpcr ∧ out.cpu.pc = keyBase + 0x78#64 ∧
      (∀ i : Fin 64, out.cpu.mem.read8 (s.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val) =
        (hmacKey input)[i.val].toBitVec) := by
  let entered : Crypto.ARM64.CallFrame.State := ⟨relocatedKeyCall os true keyBase s.cpu, s.fpcr⟩
  obtain ⟨out, events, run, observed, result, fpcr, _, _⟩ :=
    Crypto.ARM64.SHA.native_typed_first_return (s := entered) shaEntry
  have destination : entered.cpu.readReg64 .x1 = s.cpu.readReg64 .x1 := by
    simp (config := { decide := true }) [entered, relocatedKeyCall, Arm64.Reg.x1, Arm64.Reg.lr]
  have link : entered.cpu.readReg64 .x30 = keyBase + 0x78#64 := by
    simp [entered, relocatedKeyCall, Arm64.Reg.lr, pc, BitVec.add_assoc]
  refine ⟨out, events, relocated_key_call os true keyBase s.cpu pc, run, observed, result,
    fpcr, result.pc.trans link, ?_⟩
  intro i
  have packed : (hmacKey input)[i.val] = (EthLib.Base.packBytes (hmacKey input))[i.val]! := by
    rw [getElem!_pos _ _ (by
      change i.val < (hmacKey input).toArray.size
      rw [(hmacKey input).size_toArray]
      exact i.isLt)]
    rfl
  rw [packed, hmacKey_long_byte input long shaEntry.length]
  by_cases front : i.val < 32
  · rw [if_pos front]
    let j : Fin 32 := ⟨i.val, front⟩
    have value := congrArg (fun digest : Vector (BitVec 8) 32 => digest[j.val]) result.digest
    rw [destination] at value
    have length := shaEntry.length
    have bound : j.val < (EthLib.Base.packBytes (sha256 input).2).size := by
      change j.val < (sha256 input).2.toArray.size
      rw [(sha256 input).2.size_toArray]
      exact j.isLt
    rw [getElem!_pos (EthLib.Base.packBytes (sha256 input).2) i.val bound]
    simpa only [memoryBytes32, Vector.getElem_ofFn, Vector.getElem_map, sha256,
      digest, if_neg (Nat.not_le.mpr length)] using value
  · rw [if_neg front]
    have address : 32 ≤ (s.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val -
        entered.cpu.readReg64 .x1).toNat := by
      rw [destination, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
      omega
    have unchanged := result.frame _ (outsideStack i (by omega)) address
    change out.cpu.mem.cells _ = s.cpu.mem.cells _ at unchanged
    exact (read8_of_cell _ unchanged).trans (zeros i (by omega))

end Crypto.HMACSHA256.ARM64
