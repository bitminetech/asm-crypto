import Proofs.Secp256k1PointDouble.ARMTransfer
import Proofs.P256PointLoad.ARMResources

namespace Crypto.Secp256k1.PointDouble.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.PointLoad.ARM64 (FieldOp fieldAccess)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)

set_option maxRecDepth 17000
set_option maxHeartbeats 7500000

def modulusRegion (s : State) : Region := ⟨s.readReg64 .x28, 40⟩

structure Resources (base : BitVec 64) (s : State) : Prop where
  geometry : SlotGeometry s
  slotReads : ∀ i : Slot, ReadBlock s.mem (argumentAddress s i)
  slotWrites : ∀ i : Slot, i.val ≠ 9 → WriteBlock s.mem (argumentAddress s i)
  modulusRegionValid : (modulusRegion s).Valid
  modulusSeparate : ∀ i : Slot, (slotRegion s i).Disjoint (modulusRegion s)
  modulusReadable : ReadBlock s.mem (s.readReg64 .x28)
  inverseReadable : s.mem.canRead (s.readReg64 .x28 + 32#64) 8 = true
  modulus : (readLimbs s.mem (s.readReg64 .x28)).value = prime
  inverse : (s.mem.read64 (s.readReg64 .x28 + 32#64)).toNat = 0xd838091dd2253531
  loaded : ∀ routine, (imageAt base routine).CodeLoaded s.mem
  active : s.status = .Running

private theorem destination (i : CallIndex) : (operation i).dst.val ≠ 9 := by
  have all : ∀ j : CallIndex, (operation j).dst.val ≠ 9 := by decide +kernel
  exact all i

theorem branch_preserves_args (i : CallIndex) (s : State) :
    let a := entered i s
    a.readReg64 .x3 = argumentAddress s (operation i).dst ∧
    a.readReg64 .x0 = argumentAddress s (operation i).left ∧
    a.readReg64 .x1 = argumentAddress s (operation i).right ∧
    a.readReg64 .x2 = s.readReg64 .x28 ∧ a.mem = s.mem := by
  let prep := argumentsRun i s
  let d := BitVec.ofInt 64 (target (operation i).kind - (callOffset i : Int))
  have view : Prepared (operation i) s prep := prepare _ _
  have branch : entered i s = (prep.writeReg64 .lr (prep.pc + 4#64)).setPC (prep.pc + d) := by
    change Crypto.ChaCha20.ARM64.execute (.bl d) prep = _
    exact Crypto.Poly1305.ARM64.call_state _ _
  rw [branch]
  constructor
  · simpa (config := {decide := true}) [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
      Arm64.Reg.x3, Arm64.RegFile.read, Arm64.RegFile.write] using view.output
  refine ⟨?_, ?_, ?_, view.memory⟩
  · simpa (config := {decide := true}) [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
      Arm64.Reg.x0, Arm64.RegFile.read, Arm64.RegFile.write] using view.left
  · simpa (config := {decide := true}) [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
      Arm64.Reg.x1, Arm64.RegFile.read, Arm64.RegFile.write] using view.right
  · simpa (config := {decide := true}) [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
      Arm64.Reg.x2, Arm64.RegFile.read, Arm64.RegFile.write] using view.modulus

theorem call_resources {base : BitVec 64} (i : CallIndex) (s : State) (work : Resources base s)
    (right : values s (operation i).right < prime) : fieldAccess (operation i).kind (entered i s) := by
  let a := entered i s
  obtain ⟨dst, lhs, rhs, pool, memory⟩ := branch_preserves_args i s
  have leftRead : ReadBlock a.mem (a.readReg64 .x0) := by rw [memory, lhs]; exact work.slotReads _
  have rightRead : ReadBlock a.mem (a.readReg64 .x1) := by rw [memory, rhs]; exact work.slotReads _
  have modulusRead : ReadBlock a.mem (a.readReg64 .x2) := by rw [memory, pool]; exact work.modulusReadable
  have outputWrite : WriteBlock a.mem (a.readReg64 .x3) := by
    rw [memory, dst]
    exact work.slotWrites _ (destination i)
  have baseAccess : Crypto.Ed25519.ScalarAdd.ARM64.Access a :=
    ⟨⟨leftRead.first, leftRead.second, leftRead.third, leftRead.fourth⟩,
      ⟨rightRead.first, rightRead.second, rightRead.third, rightRead.fourth⟩,
      ⟨modulusRead.first, modulusRead.second, modulusRead.third, modulusRead.fourth⟩,
      ⟨outputWrite.first, outputWrite.second, outputWrite.third, outputWrite.fourth⟩⟩
  cases kind : (operation i).kind with
  | add => exact baseAccess
  | sub => exact baseAccess
  | mul =>
    have inverseRead : a.mem.canRead (a.readReg64 .x2 + 32#64) 8 = true := by
      rw [memory, pool]
      exact work.inverseReadable
    have rightReduced : (readLimbs a.mem (a.readReg64 .x1)).value < (readLimbs a.mem (a.readReg64 .x2)).value := by
      rw [memory, rhs, pool, work.modulus]
      exact right
    obtain ⟨dest, l, r, m, mem, _, _⟩ := Crypto.Ed25519.ScalarMul.ARM64.reorder_effect a
    constructor
    · rw [mem, l]; exact leftRead
    · rw [mem, r]; exact rightRead
    · rw [mem, m]; exact modulusRead
    · rw [mem, m]; exact inverseRead
    · rw [Crypto.P256.ModMul.ARM64.inverse, mem, m, memory, pool, work.modulus, work.inverse]
      constructor <;> decide +kernel
    · rw [mem, dest]; exact outputWrite
    · rw [mem, r, m]; exact rightReduced

private theorem block_after_read (m : Memory) (p dst : BitVec 64) (words : Words)
    (access : ReadBlock m p) : ReadBlock (writeLimbs m dst words) p := by
  exact ⟨writeWords_canRead _ _ _ _ _ _ access.first,
    writeWords_canRead _ _ _ _ _ _ access.second,
    writeWords_canRead _ _ _ _ _ _ access.third,
    writeWords_canRead _ _ _ _ _ _ access.fourth⟩

private theorem block_after_write (m : Memory) (p dst : BitVec 64) (words : Words)
    (access : WriteBlock m p) : WriteBlock (writeLimbs m dst words) p := by
  exact ⟨(writeWords_canWrite _ _ _ _ _ _).trans access.first,
    (writeWords_canWrite _ _ _ _ _ _).trans access.second,
    (writeWords_canWrite _ _ _ _ _ _).trans access.third,
    (writeWords_canWrite _ _ _ _ _ _).trans access.fourth⟩

/-- All address, permission and literal grants remain available after a
    checked field call writes to its own local coordinate slot. -/
theorem resources_after {base : BitVec 64} {i : CallIndex} {s t : State} {words : Words} {events}
    (old : Resources base s) (trace : LinkedExecution (imageAt base) s events t)
    (result : Returned base i s t words) : Resources base t := by
  have address (slot : Slot) : argumentAddress t slot = argumentAddress s slot := by
    simp only [argumentAddress, result.coefficientAddress, result.stack]
  have slot (j : Slot) : slotRegion t j = slotRegion s j := by rw [slotRegion, address]; rfl
  have pool : modulusRegion t = modulusRegion s := by rw [modulusRegion, result.modulusAddress]; rfl
  let dst := argumentAddress s (operation i).dst
  have proofRead : ∀ j : Slot, ReadBlock t.mem (argumentAddress t j) := by
    intro j
    rw [result.memory, address]
    exact block_after_read _ _ dst words (old.slotReads j)
  have proofWrite : ∀ j : Slot, j.val ≠ 9 → WriteBlock t.mem (argumentAddress t j) := by
    intro j bound
    rw [result.memory, address]
    exact block_after_write _ _ dst words (old.slotWrites j bound)
  have tableRead : ReadBlock t.mem (t.readReg64 .x28) := by
    rw [result.memory, result.modulusAddress]
    exact block_after_read _ _ dst words old.modulusReadable
  have inverseRead : t.mem.canRead (t.readReg64 .x28 + 32#64) 8 = true := by
    rw [result.memory, result.modulusAddress]
    exact writeWords_canRead _ _ _ _ _ _ old.inverseReadable
  have modulusWords :=
    Crypto.P256.PointLoad.kept_limbs s.mem (slotRegion s (operation i).dst) (modulusRegion s) words rfl
      (old.geometry.valid _) old.modulusRegionValid (old.modulusSeparate _) 0 (by change 0 + 32 ≤ 40; decide)
  have inverseWord :=
    Crypto.P256.PointLoad.kept_word s.mem (slotRegion s (operation i).dst) (modulusRegion s) words rfl
      (old.geometry.valid _) old.modulusRegionValid (old.modulusSeparate _) 32 (by change 32 + 8 ≤ 40; decide)
  have modulusValue : (readLimbs t.mem (t.readReg64 .x28)).value = prime := by
    rw [result.memory, result.modulusAddress]
    change (readLimbs (writeLimbs s.mem dst words) (modulusRegion s).base).value = _
    rw [show (readLimbs (writeLimbs s.mem dst words) (modulusRegion s).base) =
      readLimbs s.mem (modulusRegion s).base from by
        simpa only [slotRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using modulusWords]
    exact old.modulus
  have inverseValue : (t.mem.read64 (t.readReg64 .x28 + 32#64)).toNat = 0xd838091dd2253531 := by
    rw [result.memory, result.modulusAddress]
    change ((writeLimbs s.mem dst words).read64 ((modulusRegion s).base + BitVec.ofNat 64 32)).toNat = _
    rw [show ((writeLimbs s.mem dst words).read64 ((modulusRegion s).base + BitVec.ofNat 64 32)) =
      s.mem.read64 ((modulusRegion s).base + BitVec.ofNat 64 32) from inverseWord]
    exact old.inverse
  refine ⟨⟨fun j => by rw [slot]; exact old.geometry.valid j,
    fun j k distinct => by rw [slot, slot]; exact old.geometry.disjoint j k distinct⟩,
    proofRead, proofWrite, pool.symm ▸ old.modulusRegionValid, ?_, tableRead, inverseRead,
    modulusValue, inverseValue, fun routine => trace.keeps_code (old.loaded routine), result.status⟩
  intro j
  rw [slot, pool]
  exact old.modulusSeparate j

end Crypto.Secp256k1.PointDouble.ARM64
