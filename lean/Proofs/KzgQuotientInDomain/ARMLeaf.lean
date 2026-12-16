import Proofs.KzgFrAdd.ARMEqual
import Proofs.KzgFrSub.ARMEqual

namespace Crypto.Kzg.FrAdd.ARM64.Quotient
open Crypto.P256.ModAdd
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.P256.ModAdd.ARM64 (ReadBlock readLimbs wordAt writeLimbs)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64 restricted_scope)
open Crypto.BlsFp12Mul.ARM64 (code_view restrict_byte_read restrict_byte_write)
open Crypto.KzgFrNeg.ARM64 (scheduleOwned)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted routineImage checkStraightLine fragment_replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters decoded_register_frame nativeSaved)
open EthLib.Base.ByteOrder (ofLE toLE)
set_option maxRecDepth 15000
set_option maxHeartbeats 2400000

private theorem readable_block {r : Region} {m : Arm64.Memory} (size : 32 ≤ r.bytes)
    (h : Readable r m) : ReadBlock m r.base := by
  have each (off : Nat) (fit : off + 8 ≤ 32) : m.canRead (r.base + BitVec.ofNat 64 off) 8 = true :=
    caller_region_read _ _ h.valid h.read off 8 (Nat.le_trans fit size)
  exact ⟨by simpa using each 0 (by decide), each 8 (by decide), each 16 (by decide), each 24 (by decide)⟩

theorem operands {base : Word} (call : Invocation base) : Operands call.cpu := by
  have write (off : Nat) (fit : off + 8 ≤ 32) :
      call.cpu.mem.canWrite (call.cpu.readReg64 .x2 + BitVec.ofNat 64 off) 8 = true :=
    caller_region_write _ _ call.resultValid call.writable off 8 fit
  have pool : constantAddr call.cpu = (modulusRegion base).base := by
    simp [constantAddr, modulusRegion, call.pc]
  exact ⟨readable_block (by change 32 ≤ 32; exact Nat.le_refl _) call.left,
    readable_block (by change 32 ≤ 32; exact Nat.le_refl _) call.right,
    by rw [pool]; exact readable_block (by change 32 ≤ 32; exact Nat.le_refl _) call.constants,
    by rw [pool]; exact call.constantsMatch,
    ⟨by simpa using write 0 (by decide), write 8 (by decide), write 16 (by decide), write 24 (by decide)⟩⟩

def SerialResult (s done : Arm64.State) : Prop :=
  done.mem = writeLimbs s.mem (s.readReg64 .x2) (selectLimbs
    (readLimbs s.mem (s.readReg64 .x0)) (readLimbs s.mem (s.readReg64 .x1))
    modulusWords) ∧
  done.status = s.status ∧ done.pc = s.readReg64 .lr ∧ done.sp = s.sp ∧ done.readReg64 .x0 = 0

theorem serial_result {base : Word} (call : Invocation base) :
    SerialResult call.cpu (execute call.cpu) := serial_effect call.cpu (operands call) call.leftBound call.rightBound

theorem native_path {base : Word} (call : Invocation base) :
    ∃ events, Replay (program base) call.cpu code events (execute call.cpu) := by
  have entry : call.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using call.pc
  exact fragment_replay verified_code.2 entry call.codeLoaded ((serial_result call).2.1.trans call.live)

theorem serial_registers (s : Arm64.State) :
    Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved s (execute s) :=
  decoded_register_frame nativeSaved code s (by decide +kernel)

end Crypto.Kzg.FrAdd.ARM64.Quotient

namespace Crypto.Kzg.FrSub.ARM64.Quotient
open Crypto.P256.ModAdd
open Crypto.P256.ModAdd.ARM64 (ReadBlock readLimbs wordAt writeLimbs)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64 restricted_scope)
open Crypto.BlsFp12Mul.ARM64 (code_view restrict_byte_read restrict_byte_write)
open Crypto.KzgFrNeg.ARM64 (scheduleOwned)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted routineImage checkStraightLine fragment_replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters decoded_register_frame nativeSaved)
open EthLib.Base.ByteOrder (ofLE toLE)
set_option maxRecDepth 15000
set_option maxHeartbeats 2400000

private theorem readable_block {r : Region} {m : Arm64.Memory} (size : 32 ≤ r.bytes)
    (h : Readable r m) : ReadBlock m r.base := by
  have each (off : Nat) (fit : off + 8 ≤ 32) : m.canRead (r.base + BitVec.ofNat 64 off) 8 = true :=
    caller_region_read _ _ h.valid h.read off 8 (Nat.le_trans fit size)
  exact ⟨by simpa using each 0 (by decide), each 8 (by decide), each 16 (by decide), each 24 (by decide)⟩

theorem operands {base : Word} (call : Invocation base) : Operands call.cpu := by
  have write (off : Nat) (fit : off + 8 ≤ 32) :
      call.cpu.mem.canWrite (call.cpu.readReg64 .x2 + BitVec.ofNat 64 off) 8 = true :=
    caller_region_write _ _ call.resultValid call.writable off 8 fit
  have pool : constantAddr call.cpu = (modulusRegion base).base := by
    simp [constantAddr, modulusRegion, call.pc]
  exact ⟨readable_block (by change 32 ≤ 32; exact Nat.le_refl _) call.left,
    readable_block (by change 32 ≤ 32; exact Nat.le_refl _) call.right,
    by rw [pool]; exact readable_block (by change 32 ≤ 32; exact Nat.le_refl _) call.constants,
    by rw [pool]; exact call.constantsMatch,
    ⟨by simpa using write 0 (by decide), write 8 (by decide), write 16 (by decide), write 24 (by decide)⟩⟩

def SerialResult (s done : Arm64.State) : Prop :=
  done.mem = writeLimbs s.mem (s.readReg64 .x2) (subtractResidues
    (readLimbs s.mem (s.readReg64 .x0)) (readLimbs s.mem (s.readReg64 .x1))
    modulusWords) ∧
  done.status = s.status ∧ done.pc = s.readReg64 .lr ∧ done.sp = s.sp ∧ done.readReg64 .x0 = 0

theorem serial_result {base : Word} (call : Invocation base) :
    SerialResult call.cpu (execute call.cpu) := serial_effect call.cpu (operands call)

theorem native_path {base : Word} (call : Invocation base) :
    ∃ events, Replay (program base) call.cpu code events (execute call.cpu) := by
  have entry : call.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using call.pc
  exact fragment_replay verified_code.2 entry call.codeLoaded ((serial_result call).2.1.trans call.live)

theorem serial_registers (s : Arm64.State) :
    Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved s (execute s) :=
  decoded_register_frame nativeSaved code s (by decide +kernel)

end Crypto.Kzg.FrSub.ARM64.Quotient
