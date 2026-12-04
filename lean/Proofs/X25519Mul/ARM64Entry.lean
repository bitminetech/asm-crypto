import Proofs.X25519Mul.ARM64Columns
import Proofs.X25519Add.ARM64Serial

namespace Crypto.X25519.Mul.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.X25519.Add.ARM64 (Operands leftWords rightWords readWords load_effect loads)

def reserve (s : Arm64.State) : Arm64.State := (s.writeReg64 .sp (s.sp - 64)).advancePC

theorem reserve_effect (s : Arm64.State) :
    runDecoded [.addSubImm .W64 .SUB .sp .sp 64#12 false] s = reserve s := by
  simp [runDecoded, reserve, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg]
  change (s.writeReg64 .sp (Arm64.AddWithCarry64 s.sp (~~~64#64) true).1).advancePC = _
  rw [Crypto.ARM64.Imported.addWithCarry64_sub]

theorem init_effect (s : Arm64.State) :
    let t := runDecoded [movz .x11 0, movz .x12 0, movz .x13 0] s
    readAccumulator t = ⟨0, 0, 0⟩ ∧ leftWords t = leftWords s ∧ rightWords t = rightWords s ∧
      ColumnsFrame s t ∧ t.mem = s.mem := by
  refine ⟨?_, ?_, ?_, ⟨Crypto.AES128CTR.ARM64.decoded_register_frame _ _ _ (by rfl), rfl, rfl⟩, rfl⟩ <;>
    simp (config := {decide := true}) [runDecoded, movz, readAccumulator, leftWords, rightWords,
      Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg,
      Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8,
      Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13]

theorem entry_effect (s : Arm64.State) (ops : Operands s) :
    let t := runDecoded entry s
    readAccumulator t = ⟨0, 0, 0⟩ ∧ leftWords t = readWords s.mem (s.readReg64 .x1) ∧
      rightWords t = readWords s.mem (s.readReg64 .x2) ∧ t.sp = s.sp - 64 ∧
      t.mem = s.mem ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .lr = s.readReg64 .lr ∧
      t.status = s.status := by
  have permissions : Operands (reserve s) := ⟨ops.left, ops.right, ops.writable⟩
  have loaded := load_effect (reserve s) permissions
  have initialized := init_effect (runDecoded loads (reserve s))
  rw [entry, run_append, run_append, reserve_effect]
  refine ⟨initialized.1, initialized.2.1.trans loaded.2.1,
    initialized.2.2.1.trans loaded.2.2, initialized.2.2.2.1.stack.trans loaded.1.stack,
    initialized.2.2.2.2.trans loaded.1.mem, ?_, ?_, initialized.2.2.2.1.status.trans loaded.1.status⟩
  · exact (initialized.2.2.2.1.regs.regs 0 (by decide)).trans loaded.1.output
  · exact (initialized.2.2.2.1.regs.regs 30 (by decide)).trans loaded.1.link

end Crypto.X25519.Mul.ARM64
