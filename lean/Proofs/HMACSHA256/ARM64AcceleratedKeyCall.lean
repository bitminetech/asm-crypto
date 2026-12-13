import Proofs.HMACSHA256.ARM64LongKey
import Proofs.HMACSHA256.KeyProfileCalls
import Proofs.HMACSHA256.LinkedExecution
import Proofs.ARM64.SHABorrowedReplay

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

theorem fetched_relocated_key_call (os : System) (accelerated : Bool) (keyBase : Addr)
    (s : Arm64.State) (pc : s.pc = keyBase + 0x74#64) (live : s.status = .Running)
    (loaded : (programAt (armKey os accelerated) keyBase).CodeLoaded s.mem) :
    Arm64.Step (programAt (armKey os accelerated) keyBase) s
      (relocatedKeyCall os accelerated keyBase s) := by
  let displacement := BitVec.ofInt 64 (armSHAOffset os accelerated - 0x74)
  have decoded : decodeAt (armKey os accelerated) 0x74 = some (.bl displacement) := by
    cases os <;> cases accelerated <;> decide +kernel
  have fetched := step_at (armKey os accelerated) keyBase s 0x74 (.bl displacement)
    loaded pc (by decide) decoded live
  have actual :=
    relocated_key_call os accelerated keyBase s pc
  have decoder : decodeRange (armKey os accelerated) 0x74 1 = some [.bl displacement] := by
    cases os <;> cases accelerated <;> decide +kernel
  have result : (programAt (armKey os accelerated) keyBase).evalInst (.bl displacement) s =
      relocatedKeyCall os accelerated keyBase s := by
    unfold runRange at actual
    rw [decoder] at actual
    exact Option.some.inj actual
  exact result ▸ fetched

/-- The relocated BL and actual SHA-extension callee fill all 64 bytes after
the helper's clear. This lemma starts at the nested call boundary. -/
theorem accelerated_key_after_clear (os : System) (keyBase : Addr)
    (s : Crypto.ARM64.CallFrame.State) (input : ByteList) (extent : Nat)
    (authority : Authority) (pc : s.cpu.pc = keyBase + 0x74#64) (long : 64 < input.bytes.size)
    (loaded : (programAt (armKey os true) keyBase).CodeLoaded s.cpu.mem)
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
      Arm64.Step (programAt (armKey os true) keyBase) s.cpu entered.cpu ∧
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
  refine ⟨out, events, fetched_relocated_key_call os true keyBase s.cpu pc shaEntry.running loaded,
    run, observed, result,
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

/-- Both calls take the exact relocated BL. Their checked FEAT_SHA256
executions admit separate schedules and have the same instruction and
address observations for equal public arguments. -/
theorem accelerated_key_paired_after_clear (os : System) (keyBase : Addr)
    (s t : Arm64.State) (a b : ByteList) (extentA extentB : Nat) (authA authB : Authority)
    (pcA : s.pc = keyBase + 0x74#64) (pcB : t.pc = keyBase + 0x74#64)
    (loadedA : (programAt (armKey os true) keyBase).CodeLoaded s.mem)
    (loadedB : (programAt (armKey os true) keyBase).CodeLoaded t.mem)
    (sp : s.sp = t.sp) (src : s.readReg64 .x0 = t.readReg64 .x0)
    (dst : s.readReg64 .x1 = t.readReg64 .x1) (offset : a.offset = b.offset)
    (count : a.bytes.size = b.bytes.size)
    (entryA : Crypto.ARM64.SHA.CallerEntry (relocatedKeyTarget os true keyBase)
      (relocatedKeyCall os true keyBase s) a extentA authA)
    (entryB : Crypto.ARM64.SHA.CallerEntry (relocatedKeyTarget os true keyBase)
      (relocatedKeyCall os true keyBase t) b extentB authB)
    (envA : Crypto.ARM64.SHA.Environment (Crypto.ARM64.SHA.accessedBytes
      (relocatedKeyTarget os true keyBase) (relocatedKeyCall os true keyBase s) a extentA))
    (envB : Crypto.ARM64.SHA.Environment (Crypto.ARM64.SHA.accessedBytes
      (relocatedKeyTarget os true keyBase) (relocatedKeyCall os true keyBase t) b extentB))
    (tickA tickB : Nat) (cost : Crypto.ARM64.SHA.Event → Nat) :
    let target := relocatedKeyTarget os true keyBase
    let enterA := relocatedKeyCall os true keyBase s
    let enterB := relocatedKeyCall os true keyBase t
    ∃ outA outB events,
      Arm64.Step (programAt (armKey os true) keyBase) s enterA ∧
      Arm64.Step (programAt (armKey os true) keyBase) t enterB ∧
      Crypto.ARM64.SHA.runScheduled target envA events.length tickA enterA = some (outA, events) ∧
      Crypto.ARM64.SHA.runScheduled target envB events.length tickB enterB = some (outB, events) := by
  let enterA := relocatedKeyCall os true keyBase s
  let enterB := relocatedKeyCall os true keyBase t
  have same : Crypto.ARM64.SHA.PublicInputs enterA enterB := by
    refine ⟨sp, ?_, ?_, ?_, ?_⟩
    · simpa (config := { decide := true }) [enterA, enterB, relocatedKeyCall, Arm64.Reg.lr, Arm64.Reg.x0] using src
    · simpa (config := { decide := true }) [enterA, enterB, relocatedKeyCall, Arm64.Reg.lr, Arm64.Reg.x1] using dst
    · exact entryA.encoded.offset.trans ((congrArg (BitVec.ofNat 64) offset).trans entryB.encoded.offset.symm)
    · simp [enterA, enterB, relocatedKeyCall, Arm64.Reg.lr, pcA, pcB]
  obtain ⟨outA, outB, traceA, traceB, runA, runB, sameTrace, _⟩ :=
    Crypto.ARM64.SHA.native_scheduled_noninterference entryA entryB same count envA envB tickA tickB cost
  subst traceB
  exact ⟨outA, outB, traceA, fetched_relocated_key_call os true keyBase s pcA entryA.running loadedA,
    fetched_relocated_key_call os true keyBase t pcB entryB.running loadedB, runA, runB⟩

end Crypto.HMACSHA256.ARM64
