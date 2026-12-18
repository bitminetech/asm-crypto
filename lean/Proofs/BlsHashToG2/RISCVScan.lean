import Proofs.BlsHashToG2.RISCVDispatch
import Proofs.BlsG2Compress.RISCVScanReplay

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.RISCV64

open Crypto.RISCV64 (CPU Addr reg_put reg_advance reg_zero)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.Poly1305.RISCV64 (callerEnter caller_enter_execution reservedStack savedBase)
open Crypto.BlsFp6Mul.RISCV64 (move)
open Crypto.BlsFpNeg (Words)

open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsG2Compress.RISCV64 (loopCode same_loop scanBody)

def scanStart : List Op := [insn (.addi 29 21 1608) 4, insn (.addi 7 0 12) 2, insn (.addi 5 0 0) 2]

theorem scan_shape : checkFragment 78 scanStart = true ∧ checkFragment 86 scanBody = true := by
  decide +kernel

def scanReady (s : CPU) := execute scanStart s
def scanned (s : CPU) := Crypto.Poly1305.RISCV64.execute (loopCode 12) s
structure ScanStart (s t : CPU) : Prop where
  gp : t.reg 3#5 = s.reg 3#5
  tp : t.reg 4#5 = s.reg 4#5
  cursor : t.reg 29#5 = s.reg 21#5 + 1608#64
  count : t.reg 7#5 = 12#64
  acc : t.reg 5#5 = 0#64
  sp : t.reg 2#5 = s.reg 2#5
  input : t.reg 21#5 = s.reg 21#5
  output : t.reg 20#5 = s.reg 20#5
  pc : t.pc = s.pc + 8#64
  memory : t.mem = s.mem

set_option maxRecDepth 15000 in
theorem scan_prepared (s : CPU) : ScanStart s (scanReady s) := by
  constructor <;> simp (config := {decide := true}) [scanReady, scanStart, insn, execute, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, Crypto.RISCV64.reg_advance, BitVec.add_assoc]

set_option maxRecDepth 16500 in
set_option maxHeartbeats 5600000 in
theorem scan_finished (s : CPU) : Crypto.BlsFp2SignBit.RISCV64.StandardCall.Reduction (scanReady s) (scanned (scanReady s)) 12 := by
  rw [scanned, same_loop]
  exact Crypto.BlsFp2SignBit.RISCV64.StandardCall.fold_effect (scanReady s) 12 (by decide) (scan_prepared s).count


open Crypto.X25519.Add.RISCV64 (scalar execute_append)
private def foldCore : List Crypto.Poly1305.RISCV64.Op :=
  [scalar (.load .double 6 29 0) 4, scalar (.or 5 5 6) 4,
   scalar (.addi 29 29 8) 2, scalar (.addi 7 7 (-1#64)) 2]

private def foldBranch : Crypto.Poly1305.RISCV64.Op := scalar (.branch .ne 7 0 (-12#64)) 4

private theorem branch_effect (s : CPU) :
    Crypto.Poly1305.RISCV64.execute [foldBranch] s = {s with pc := if s.reg 7#5 = 0#64 then s.pc + 4#64 else s.pc + (-12#64)} := by
  simp [foldBranch, Crypto.Poly1305.RISCV64.execute, scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken]
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  rw [zero]
  split <;> simp_all [CPU.advance]


private theorem fixed_step (s : CPU) :
    let t := Crypto.Poly1305.RISCV64.execute Crypto.BlsFp2SignBit.RISCV64.StandardCall.foldStep s
    t.reg 3#5 = s.reg 3#5 ∧ t.reg 4#5 = s.reg 4#5 ∧
      t.reg 20#5 = s.reg 20#5 ∧ t.reg 21#5 = s.reg 21#5 := by
  rw [show Crypto.BlsFp2SignBit.RISCV64.StandardCall.foldStep = foldCore ++ [foldBranch] from rfl,
    execute_append,branch_effect]
  change (Crypto.Poly1305.RISCV64.execute foldCore s).reg 3#5 = _ ∧
    (Crypto.Poly1305.RISCV64.execute foldCore s).reg 4#5 = _ ∧
    (Crypto.Poly1305.RISCV64.execute foldCore s).reg 20#5 = _ ∧
    (Crypto.Poly1305.RISCV64.execute foldCore s).reg 21#5 = _
  simp (config := {decide := true}) [foldCore,Crypto.Poly1305.RISCV64.execute,scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,reg_put]

theorem scan_fixed (s : CPU) (n : Nat) :
    let t := Crypto.Poly1305.RISCV64.execute (loopCode n) s
    t.reg 3#5 = s.reg 3#5 ∧ t.reg 4#5 = s.reg 4#5 ∧
      t.reg 20#5 = s.reg 20#5 ∧ t.reg 21#5 = s.reg 21#5 := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    let next := Crypto.Poly1305.RISCV64.execute Crypto.BlsFp2SignBit.RISCV64.StandardCall.foldStep s
    have first := fixed_step s
    have expand : loopCode (n+1) = Crypto.BlsFp2SignBit.RISCV64.StandardCall.foldStep ++ loopCode n := rfl
    rw [expand,Crypto.X25519.Add.RISCV64.execute_append]
    exact ⟨(ih next).1.trans first.1,(ih next).2.1.trans first.2.1,
      (ih next).2.2.1.trans first.2.2.1,(ih next).2.2.2.trans first.2.2.2⟩

#print axioms scan_shape
#print axioms scan_prepared
#print axioms scan_finished
#print axioms scan_fixed

end Crypto.BlsHashToG2.RISCV64
