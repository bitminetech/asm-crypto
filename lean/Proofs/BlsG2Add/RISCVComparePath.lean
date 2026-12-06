import Proofs.BlsG2Add.RISCVCompare
import Proofs.BlsG2Add.RISCVLoopPath

set_option autoImplicit false
set_option maxRecDepth 15500
set_option maxHeartbeats 5800000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_put reg_zero reg_advance pc_put pc_advance)
open Crypto.BlsG2Double (Pair)
open Crypto.BlsG2Double.RISCV64 (loop loopEvents)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_core observations DataGrants run_keeps_register)
open Crypto.Poly1305.RISCV64 (execute scalar)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def compareInit (s : CPU) (left right : Addr) := execute (compareSetup left right) s

def compareOutput (s : CPU) (left right : Addr) := loop compareCycle 12 (compareInit s left right)

theorem compare_init (s : CPU) (left right : Addr) :
    let t := compareInit s left right
    t.mem = s.mem ∧ t.reg 29#5 = s.reg 2#5+left ∧ t.reg 30#5 = s.reg 2#5+right ∧
      t.reg 7#5 = 12#64 ∧ t.reg 5#5 = 0#64 ∧ t.pc = s.pc+12#64 := by
  simp [compareInit,compareSetup,imm,execute,scalar,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,reg_put,reg_zero,reg_advance,pc_put,pc_advance,
    show s.reg 0#5 = 0#64 from reg_zero s,BitVec.add_assoc]

theorem masked_value (s : CPU) (d : Reg) (real : d ≠ 0#5) :
    let t := runDecoded (masked d) s
    t.mem = s.mem ∧ t.reg d = mask (s.reg 5#5 == 0#64) ∧ t.pc = s.pc+8#64 := by
  have reg0 : ((s.advance 4).put d (if s.reg 5#5 = 0#64 then 1 else 0)).reg 0#5 = 0#64 := reg_zero _
  by_cases h : s.reg 5#5 = 0#64 <;>
    simp [masked,negate,runDecoded,Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,reg_put,reg_advance,pc_put,pc_advance,real,reg0,h,mask,BlsG1Add.mask,
      BitVec.add_assoc]

theorem compare_loop_path {base : Addr} (c : Invocation base) {start : CPU} {off : Nat}
    (placed : Placed c.cpu start) (location : start.pc = c.cpu.pc+BitVec.ofNat 64 off)
    (count : start.reg 7#5 = 12#64)
    (exactCode : checkFragment riscvInstructions off (aesOps compareCycle) = true)
    (left : ∀ i : Fin 12, (Access.read (start.reg 29#5+BitVec.ofNat 64 (8 * i.val)) .double).permitted start.mem = true)
    (right : ∀ i : Fin 12, (Access.read (start.reg 30#5+BitVec.ofNat 64 (8 * i.val)) .double).permitted start.mem = true) :
    Path c.cpu start (loopEvents compareCycle start 12) (loop compareCycle 12 start) := by
  apply loop_path placed exactCode 12
  · intro i fits
    rw [(comparison_loop start count i (by omega)).pc,if_neg (by omega : i ≠ 12)]
    exact location
  · intro i fits
    have known := comparison_loop start count i (by omega)
    apply compare_grants
    · rw [known.left,known.mem]
      exact left ⟨i,fits⟩
    · rw [known.right,known.mem]
      exact right ⟨i,fits⟩

private theorem holds_register {ops : List Op} (s : CPU) (r : Reg)
    (known : ops.all (fun op => op.registerTarget != some r) = true) :
    (runDecoded ops s).reg r = s.reg r := by
  apply run_keeps_register
  exact fun op inList => bne_iff_ne.mp (List.all_eq_true.mp known op inList)

theorem compare_reg {s : CPU} (n : Nat) (r : Reg)
    (known : (aesOps compareCycle).all (fun op => op.registerTarget != some r) = true) :
    (loop compareCycle n s).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (execute compareCycle (loop compareCycle n s)).reg r = _
    rw [← run_core]
    exact (holds_register _ r known).trans ih

attribute [local irreducible] compareInit loop

theorem compare_addresses (s : CPU) (left right : Addr) :
    let t := compareOutput s left right
    t.mem = s.mem ∧ t.pc = s.pc+38#64 ∧
      (t.reg 5#5 == 0#64) = pairEqual
        (BlsFp6Neg.readFp2 s.mem (s.reg 2#5+left)).values
        (BlsFp6Neg.readFp2 s.mem (s.reg 2#5+right)).values := by
  let init := compareInit s left right
  obtain ⟨mem,leftPtr,rightPtr,count,zero,location⟩ := compare_init s left right
  have final := comparison_loop init count 12 (by decide)
  refine ⟨final.mem.trans mem,?_,?_⟩
  · change (loop compareCycle 12 init).pc = _
    rw [final.pc,if_pos rfl]
    change init.pc = _ at location
    rw [location,BitVec.add_assoc]
    rfl
  · change ((loop compareCycle 12 init).reg 5#5 == 0#64) = _
    have exactValue := compare_complete init count zero
    dsimp only at exactValue
    change init.mem = _ at mem
    change init.reg 29#5 = _ at leftPtr
    change init.reg 30#5 = _ at rightPtr
    have memL : BlsFp6Neg.readFp2 init.mem (init.reg 29#5) =
        BlsFp6Neg.readFp2 s.mem (s.reg 2#5+left) := by rw [mem,leftPtr]
    have memR : BlsFp6Neg.readFp2 init.mem (init.reg 30#5) =
        BlsFp6Neg.readFp2 s.mem (s.reg 2#5+right) := by rw [mem,rightPtr]
    rwa [memL,memR] at exactValue

end Crypto.BlsG2Add.RISCV64
