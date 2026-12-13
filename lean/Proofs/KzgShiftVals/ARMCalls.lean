import Proofs.KzgShiftVals.ARMProduct

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation caller_region_read caller_region_write)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt call_state)
open Crypto.P256.ModAdd.ARM64 (readLimbs ReadBlock WriteBlock)
open Crypto.Baseline (Region)
open Crypto.Kzg.FrMul.ARM64 (constantAddr modulusRegion Operands)
open Crypto.Kzg.FrSub (modulusWords modulus)
open Crypto.Kzg.FrMul (negInverse)

def callIntoProduct (off : Nat) (s : State) :=
  execute (.bl (BitVec.ofInt 64 (arm64MultiplyDelta - off))) s

structure CallEntry (base : Word) (off : Nat) (before after : State) : Prop where
  target : after.pc = multiplyBase base
  link : after.readReg64 .lr = base + BitVec.ofNat 64 (off + 4)
  stack : after.sp = before.sp
  left : after.readReg64 .x0 = before.readReg64 .x0
  right : after.readReg64 .x1 = before.readReg64 .x1
  destination : after.readReg64 .x2 = before.readReg64 .x2
  memory : after.mem = before.mem
  live : after.status = before.status

private theorem call_fields {base : Word} {s : State} {off : Nat} (site : s.pc = base + BitVec.ofNat 64 off) :
    CallEntry base off s (callIntoProduct off s) := by
  unfold callIntoProduct
  rw [call_state]
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, rfl, rfl⟩
  · change s.pc + BitVec.ofInt 64 (arm64MultiplyDelta - off) = _
    rw [site, multiplyBase, BitVec.add_assoc]
    have cast : BitVec.ofNat 64 off = BitVec.ofInt 64 (off : Int) := rfl
    have cancel : (off : Int) + (arm64MultiplyDelta - (off : Int)) = arm64MultiplyDelta := by omega
    rw [cast, ← BitVec.ofInt_add, cancel]
  · change s.pc + 4#64 = _
    rw [site, BitVec.add_assoc, BitVec.ofNat_add]
  all_goals rfl

theorem enter_product {base : Word} {s : State} {off : Nat}
    (site : s.pc = base + BitVec.ofNat 64 off)
    (fits : off < 2 ^ 64)
    (opcode : decodeAt image off = some (.bl (BitVec.ofInt 64 (arm64MultiplyDelta - off))))
    (loaded : (imageAt base .shift).CodeLoaded s.mem) (active : s.status = .Running) :
    CallEntry base off s (callIntoProduct off s) ∧ LinkedExecution (imageAt base) s
      [instructionObservation (.bl (BitVec.ofInt 64 (arm64MultiplyDelta - off))) s] (callIntoProduct off s) := by
  have fields := call_fields site
  exact ⟨fields, wrapper_step site fits opcode loaded active (.call _) (fields.live.trans active)⟩

theorem enter_value {base : Word} {s : State} (site : s.pc = base + BitVec.ofNat 64 arm64ValueCall)
    (loaded : (imageAt base .shift).CodeLoaded s.mem) (active : s.status = .Running) :
    CallEntry base arm64ValueCall s (callIntoProduct arm64ValueCall s) ∧
      LinkedExecution (imageAt base) s [instructionObservation valueCall s] (callIntoProduct arm64ValueCall s) :=
  enter_product site (by decide) fragments_checked.2.2.2.2.1 loaded active

theorem enter_power {base : Word} {s : State} (site : s.pc = base + BitVec.ofNat 64 arm64PowerCall)
    (loaded : (imageAt base .shift).CodeLoaded s.mem) (active : s.status = .Running) :
    CallEntry base arm64PowerCall s (callIntoProduct arm64PowerCall s) ∧
      LinkedExecution (imageAt base) s [instructionObservation powerCall s] (callIntoProduct arm64PowerCall s) :=
  enter_product site (by decide) fragments_checked.2.2.2.2.2.2.2.1 loaded active

private theorem block_read (m : Memory) (r : Region) (valid : r.Valid) (size : 32 ≤ r.bytes)
    (allows : ∀ p, r.Contains p → m.canRead p 1 = true) : ReadBlock m r.base := by
  have atOffset (off : Nat) (inside : off + 8 ≤ 32) :=
    caller_region_read m r valid allows off 8 (inside.trans size)
  exact ⟨by simpa only [BitVec.add_zero] using atOffset 0 (by decide), atOffset 8 (by decide),
    atOffset 16 (by decide), atOffset 24 (by decide)⟩

private theorem block_write (m : Memory) (r : Region) (valid : r.Valid) (size : 32 ≤ r.bytes)
    (allows : ∀ p, r.Contains p → m.canWrite p 1 = true) : WriteBlock m r.base := by
  have atOffset (off : Nat) (inside : off + 8 ≤ 32) :=
    caller_region_write m r valid allows off 8 (inside.trans size)
  exact ⟨by simpa only [BitVec.add_zero] using atOffset 0 (by decide), atOffset 8 (by decide),
    atOffset 16 (by decide), atOffset 24 (by decide)⟩

theorem operands_of_regions {base : Word} (s : State) (output a b : Region)
    (pc : s.pc = multiplyBase base)
    (outAddress : s.readReg64 .x2 = output.base) (leftAddress : s.readReg64 .x0 = a.base)
    (rightAddress : s.readReg64 .x1 = b.base)
    (outValid : output.Valid) (leftValid : a.Valid) (rightValid : b.Valid)
    (outSize : 32 ≤ output.bytes) (leftSize : 32 ≤ a.bytes) (rightSize : 32 ≤ b.bytes)
    (leftRead : ∀ p, a.Contains p → s.mem.canRead p 1 = true)
    (rightRead : ∀ p, b.Contains p → s.mem.canRead p 1 = true)
    (outWrite : ∀ p, output.Contains p → s.mem.canWrite p 1 = true)
    (poolValid : (modulusRegion (multiplyBase base)).Valid)
    (poolRead : ∀ p, (modulusRegion (multiplyBase base)).Contains p → s.mem.canRead p 1 = true)
    (pool : readLimbs s.mem (modulusRegion (multiplyBase base)).base = modulusWords)
    (inverse : s.mem.read64 ((modulusRegion (multiplyBase base)).base + 32#64) = BitVec.ofNat 64 negInverse)
    (reduced : (readLimbs s.mem b.base).value < modulus) :
    Operands s := by
  have constant : constantAddr s = (modulusRegion (multiplyBase base)).base := by simp [constantAddr, pc, modulusRegion]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [leftAddress]; exact block_read s.mem a leftValid leftSize leftRead
  · rw [rightAddress]; exact block_read s.mem b rightValid rightSize rightRead
  · rw [constant]; exact block_read s.mem _ poolValid (by change 32 ≤ 40; decide) poolRead
  · exact (congrArg (readLimbs s.mem) constant).trans pool
  · rw [constant]; exact caller_region_read s.mem _ poolValid poolRead 32 8 (by change 32 + 8 ≤ 40; decide)
  · rw [constant]; exact inverse
  · rw [outAddress]; exact block_write s.mem output outValid outSize outWrite
  · rw [rightAddress]; exact reduced

end Crypto.Kzg.ShiftVals.ARM64
