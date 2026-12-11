import Proofs.X25519MulStandard.ARM64Columns
import Proofs.X25519Add.ARM64Serial

namespace Crypto.X25519.Mul.Standard.ARM64


open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.X25519.Add.ARM64 (leftWords rightWords readWords)

structure Operands (s : Arm64.State) : Prop where
  left : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (i.val * 8)) 8 = true
  right : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x1 + BitVec.ofNat 64 (i.val * 8)) 8 = true
  writable : ∀ i : Fin 4, s.mem.canWrite (s.readReg64 .x2 + BitVec.ofNat 64 (i.val * 8)) 8 = true

structure Frame (s t : Arm64.State) : Prop where
  mem : t.mem = s.mem
  output : t.readReg64 .x2 = s.readReg64 .x2
  link : t.readReg64 .lr = s.readReg64 .lr
  stack : t.sp = s.sp
  status : t.status = s.status

theorem Frame.trans {a b c : Arm64.State} (ab : Frame a b) (bc : Frame b c) : Frame a c :=
  ⟨bc.mem.trans ab.mem, bc.output.trans ab.output, bc.link.trans ab.link,
    bc.stack.trans ab.stack, bc.status.trans ab.status⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem load_effect (s : Arm64.State) (ops : Operands s) :
    let out := runDecoded loads s
    Frame s out ∧ leftWords out = readWords s.mem (s.readReg64 .x0) ∧
      rightWords out = readWords s.mem (s.readReg64 .x1) := by
  have a0 := ops.left 0
  have a1 := ops.left 1
  have a2 := ops.left 2
  have a3 := ops.left 3
  have b0 := ops.right 0
  have b1 := ops.right 1
  have b2 := ops.right 2
  have b3 := ops.right 3
  simp (config := {decide := true}) [Arm64.Reg.x0, Arm64.Reg.x1] at a0 a1 a2 a3 b0 b1 b2 b3
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [loads, runDecoded, leftWords, rightWords, readWords,
      Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.writeReg, Arm64.Memory.readSized,
      Arm64.Reg.x2, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
      Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.lr, BitVec.add_assoc,
      a0, a1, a2, a3, b0, b1, b2, b3]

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
    readAccumulator t = ⟨0, 0, 0⟩ ∧ leftWords t = readWords s.mem (s.readReg64 .x0) ∧
      rightWords t = readWords s.mem (s.readReg64 .x1) ∧ t.sp = s.sp - 64 ∧
      t.mem = s.mem ∧ t.readReg64 .x2 = s.readReg64 .x2 ∧ t.readReg64 .lr = s.readReg64 .lr ∧
      t.status = s.status := by
  have permissions : Operands (reserve s) := ⟨ops.left, ops.right, ops.writable⟩
  have loaded := load_effect (reserve s) permissions
  have initialized := init_effect (runDecoded loads (reserve s))
  rw [entry, run_append, run_append, reserve_effect]
  refine ⟨initialized.1, initialized.2.1.trans loaded.2.1,
    initialized.2.2.1.trans loaded.2.2, initialized.2.2.2.1.stack.trans loaded.1.stack,
    initialized.2.2.2.2.trans loaded.1.mem, ?_, ?_, initialized.2.2.2.1.status.trans loaded.1.status⟩
  · exact (initialized.2.2.2.1.regs.regs 2 (by decide)).trans loaded.1.output
  · exact (initialized.2.2.2.1.regs.regs 30 (by decide)).trans loaded.1.link

end Crypto.X25519.Mul.Standard.ARM64
