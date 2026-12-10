import Proofs.BlsG1Add.RISCVStandardSelectLoop
import Proofs.BlsG1Add.Predicates

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access reg_put reg_advance pc_put pc_advance reg_zero)
open Crypto.Poly1305.RISCV64 (Op execute scalar)
open Crypto.AES128CTR.RISCV64 (DataGrants DataOperand FixedOperands observations run_core data_grants_append)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def compareCode : List Op :=
  [scalar (.load .double 6 29 0#64) 4, scalar (.load .double 28 30 0#64) 4,
   scalar (.xor 6 6 28) 4, scalar (.or 5 5 6) 4, scalar (.addi 29 29 8#64) 2,
   scalar (.addi 30 30 8#64) 2, scalar (.addi 7 7 (-1#64)) 2, scalar (.branch .ne 7 0 (-22#64)) 4]

def zeroCode : List Op :=
  [scalar (.load .double 6 29 0#64) 4, scalar (.or 5 5 6) 4, scalar (.addi 29 29 8#64) 2,
   scalar (.addi 7 7 (-1#64)) 2, scalar (.branch .ne 7 0 (-12#64)) 4]

def scanCode (compare : Bool) := if compare then compareCode else zeroCode

theorem exact_scan_sites :
    checkFragment riscvSelectInstructions 18 (aesOps compareCode) = true ∧
    checkFragment riscvSelectInstructions 64 (aesOps compareCode) = true ∧
    checkFragment riscvSelectInstructions 106 (aesOps zeroCode) = true ∧
    checkFragment riscvSelectInstructions 138 (aesOps zeroCode) = true := by decide +kernel

def scanWord (compare : Bool) (s : CPU) : Addr :=
  s.mem.read64 (s.reg 29#5) ^^^ (if compare then s.mem.read64 (s.reg 30#5) else 0#64)

structure ScanStep (compare : Bool) (s t : CPU) : Prop where
  memory : t.mem = s.mem
  left : t.reg 29#5 = s.reg 29#5+8#64
  right : t.reg 30#5 = s.reg 30#5 + if compare then 8#64 else 0#64
  count : t.reg 7#5 = s.reg 7#5-1#64
  result : t.reg 5#5 = s.reg 5#5 ||| scanWord compare s
  unchanged : ∀ r : BitVec 5, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 28#5 →
    r ≠ 29#5 → r ≠ 30#5 → t.reg r = s.reg r
  pc : t.pc = if s.reg 7#5 = 1#64 then s.pc + (if compare then 26#64 else 16#64) else s.pc

private theorem once (w : Addr) : w + 18446744073709551615#64 = 0#64 ↔ w = 1#64 := by
  change w + (-1#64 : Addr) = 0#64 ↔ w = 1#64
  rw [← BitVec.sub_eq_add_neg]
  bv_omega

private theorem reg_at_pc (s : CPU) (p : Addr) (r : BitVec 5) :
    ({s with pc := p} : CPU).reg r = s.reg r := rfl

private theorem dec_count (x : Addr) : x + 18446744073709551615#64 = x-1#64 := by
  bv_omega

private def scanHead (compare : Bool) := (scanCode compare).dropLast
private def branchScan (compare : Bool) := scalar (.branch .ne 7 0 (if compare then -22#64 else -12#64)) 4

private theorem scan_partition (compare : Bool) : scanCode compare = scanHead compare ++ [branchScan compare] := by
  cases compare <;> rfl

private theorem branch_behavior (compare : Bool) (s : CPU) :
    let t := (branchScan compare).step s
    t.mem = s.mem ∧ (∀ r, t.reg r = s.reg r) ∧
      t.pc = if s.reg 7#5 = 0#64 then s.pc+4#64 else s.pc + (if compare then -22#64 else -12#64) := by
  by_cases done : s.reg 7#5 = 0#64
  all_goals
    simp [branchScan,scalar,Op.step,Crypto.Poly1305.RISCV64.scalar,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
      show s.reg 0#5 = 0#64 from reg_zero s,done,pc_advance,reg_advance]
  all_goals exact fun _ => rfl

private theorem head_effect (compare : Bool) (s : CPU) :
    let t := execute (scanHead compare) s
    t.mem = s.mem ∧ t.reg 29#5 = s.reg 29#5+8#64 ∧
      t.reg 30#5 = s.reg 30#5 + (if compare then 8#64 else 0#64) ∧ t.reg 7#5 = s.reg 7#5-1#64 ∧
      t.reg 5#5 = s.reg 5#5 ||| scanWord compare s ∧
      (∀ r : BitVec 5, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 28#5 →
        r ≠ 29#5 → r ≠ 30#5 → t.reg r = s.reg r) ∧
      t.pc = s.pc + (if compare then 22#64 else 12#64) := by
  cases compare <;>
    simp [scanHead,scanCode,compareCode,zeroCode,scanWord,scalar,execute,Op.step,Crypto.Poly1305.RISCV64.scalar,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Width.load,reg_put,reg_advance,pc_put,pc_advance,dec_count,BitVec.add_assoc]
  all_goals
    intro r a b c d e f
    by_cases rz : r = 0#5 <;> simp [rz,a,b,c,d,e,f,reg_put,reg_advance,show s.reg 0#5 = 0#64 from reg_zero s]

theorem scan_step (compare : Bool) (s : CPU) : ScanStep compare s (execute (scanCode compare) s) := by
  let t := execute (scanHead compare) s
  let out := (branchScan compare).step t
  have form : execute (scanCode compare) s = out := by
    rw [scan_partition compare,Crypto.Poly1305.RISCV64.execute_append]
    rfl
  obtain ⟨mem,left,right,count,acc,keep,pc⟩ := head_effect compare s
  obtain ⟨mem',registers,pc'⟩ := branch_behavior compare t
  rw [form]
  refine ⟨mem'.trans mem,(registers _).trans left,(registers _).trans right,(registers _).trans count,
    (registers _).trans acc,fun r a b c d e f => (registers _).trans (keep r a b c d e f),?_⟩
  have final : t.reg 7#5 = 0#64 ↔ s.reg 7#5 = 1#64 := by
    change t.reg 7#5 = 0#64 ↔ _
    rw [show t.reg 7#5 = s.reg 7#5-1#64 from count, BitVec.sub_eq_add_neg]
    exact once (s.reg 7#5)
  rw [pc',show t.pc = _ from pc]
  cases compare <;> simp [final,BitVec.add_assoc]

end Crypto.BlsG1Add.Standard.RISCV64
