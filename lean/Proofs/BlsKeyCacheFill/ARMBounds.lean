import Proofs.BlsKeyCacheFill.ARMCapture
import Proofs.BlsKeyCacheFill.Bounds
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.BlsKeyCacheFill.ARM64
open Crypto.ARM64.Imported
open Arm64 (State Instr)
open Crypto.X25519.Mul.ARM64 (mov)

set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

theorem bounds_bytes :
    loadBounds = [.ldr .W64 .X64 false .x20 (.Offset .x1 0),
      .ldr .W64 .X64 false .x2 (.Offset .x2 0),mov .x22 .x3,
      .ldr .W64 .X64 false .x9 (.Offset .x22 24)] ∧
    sumGate = [.addSubShift .W64 .ADDS .x21 .x20 .x2 .LSL 0,.bCond .CS 12] ∧
    compareCount = [.addSubShift .W64 .SUBS .xzr .x21 .x9 .LSL 0,.bCond .LS 8] ∧
    clipEnd = [mov .x21 .x9] ∧
    checkEnd = [.addSubShift .W64 .SUBS .xzr .x20 .x21 .LSL 0,.bCond .CS 252] := by
  decide +kernel

theorem carry_add (x y : Word) :
    (Arm64.AddWithCarry64 x y false).2.c = decide (x+y < x) := by
  have lt : y.toNat + x.toNat < 2^65 := by have := x.isLt; have := y.isLt; omega
  change (0#65 + (y.setWidth 65 + x.setWidth 65)).msb = _
  simp only [BitVec.zero_add,BitVec.msb_eq_decide,BitVec.toNat_add,
    BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65),Nat.mod_eq_of_lt lt,wraps]
  rw [Nat.add_comm y.toNat x.toNat]

theorem lower_same (x y : Word) :
    Arm64.ConditionHolds .LS (Arm64.AddWithCarry64 x (~~~y) true).2 = decide (x ≤ y) := by
  have zero : (Arm64.AddWithCarry64 x (~~~y) true).2.z = (x-y == 0#64) :=
    congrArg (fun w => w == 0#64) (addWithCarry64_sub x y)
  rw [Arm64.ConditionHolds,carry64_sub_ge,zero]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.le_def, BitVec.sub_eq_iff_eq_add]
  rw [← BitVec.toNat_inj]
  omega

structure Loaded (s t : State) : Prop where
  stack : t.sp = s.sp
  keys : t.readReg64 .x19 = s.readReg64 .x19
  first : t.readReg64 .x20 = s.mem.read64 (s.readReg64 .x1)
  count : t.readReg64 .x2 = s.mem.read64 (s.readReg64 .x2)
  cache : t.readReg64 .x22 = s.readReg64 .x3
  capacity : t.readReg64 .x9 = s.mem.read64 (s.readReg64 .x3 + 24#64)
  pc : t.pc = s.pc + 16#64
  mem : t.mem = s.mem
  live : t.status = s.status

theorem bounds_load (s : State) (r : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (c : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (n : s.mem.canRead (s.readReg64 .x3 + 24#64) 8 = true) :
    Loaded s (runDecoded loadBounds s) := by
  rw [bounds_bytes.1]
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at r c n
  constructor <;>
    simp (config := {decide := true}) [runDecoded,Arm64.execInstWithSvc,
      Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,mov,
      Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
      Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,Arm64.Memory.readSized,BitVec.add_assoc,r,c,n]

end Crypto.BlsKeyCacheFill.ARM64
