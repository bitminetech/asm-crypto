import Proofs.Ed25519ScalarReduce.RISCVFinalMemory

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

open Crypto.Ed25519.ScalarReduce.ARM64 (modulusLimbs order_words)
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute align_link)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModMul.RISCV64 (Inputs SerialResult computed_output constantRegion rightRegion initialModulus
  initialInverse load_limbs_outside read_outside_stack)

def afterFinal (s : CPU) := execute ScalarMul.RISCV64.program (finalEntry s)

attribute [local irreducible] finalEntry beforeFinal afterSum ScalarMul.RISCV64.reordered

theorem Invocation.final_child_inputs {base : Addr} (call : Invocation base) :
    Inputs (ScalarMul.RISCV64.reordered (finalEntry call.cpu)) := by
  let t := ScalarMul.RISCV64.reordered (finalEntry call.cpu)
  have geometry := call.final_footprint
  have valid := call.final_regions
  have table := load_limbs_outside t valid.stack (constantRegion t) valid.constants valid.constantsSeparate
    (by change 32 ≤ 40; decide)
  have right := load_limbs_outside t valid.stack (rightRegion t) valid.right valid.rightSeparate
    (by change 32 ≤ 32; decide)
  have inv := read_outside_stack t valid.stack (constantRegion t) valid.constants valid.constantsSeparate 32
    (by change 40 ≤ 40; decide)
  have atTable : readLimbs t.mem (constantRegion t).base = modulusLimbs 0 := by
    rw [geometry.header, ScalarMul.RISCV64.reorder_memory]
    exact pool_words _ _ call.final_pool_word 0 (by decide)
  have atRight : readLimbs t.mem (rightRegion t).base = literalWords := by
    rw [geometry.right, ScalarMul.RISCV64.reorder_memory]
    change readLimbs (finalEntry call.cpu).mem ((stackRegion call.cpu).base + 64#64) = _
    have slot : (localRegion call.cpu).base + 32#64 = (stackRegion call.cpu).base + 64#64 := by
      change (stackRegion call.cpu).base + 32#64 + 32#64 = _
      bv_omega
    rw [← slot]
    exact call.literal_at_final
  have atInv : t.mem.read64 ((constantRegion t).base + BitVec.ofNat 64 32) = BitVec.ofNat 64 modulusWords[4]! := by
    rw [geometry.header, ScalarMul.RISCV64.reorder_memory]
    have word := call.final_pool_word 4
    change (finalEntry call.cpu).mem.read64 ((poolRegion base).base + 0#64 + 32#64) = _
    rwa [BitVec.add_zero]
  have tableValue : initialModulus t = order :=
    (congrArg Words.value (table.trans atTable)).trans order_words
  have inverse : initialInverse t = negativeInverse := congrArg BitVec.toNat (inv.trans atInv)
  refine ⟨?_, ?_⟩
  · rw [tableValue, inverse]
    exact modulus_valid
  · change (readLimbs (Crypto.P256.ModMul.RISCV64.savedMemory t) (rightRegion t).base).value < initialModulus t
    rw [right, atRight, tableValue]
    decide +kernel

structure FinalRun (base : Addr) (cpu : CPU) (answer : Words) : Prop where
  arithmetic : SerialResult (ScalarMul.RISCV64.reordered (finalEntry cpu)) (afterFinal cpu) answer
  cursor : (afterFinal cpu).pc = base + 148#64
  stack : (afterFinal cpu).reg 2 = (localRegion cpu).base
  status : (afterFinal cpu).reg 10 = 0

theorem Invocation.final_run {base : Addr} (call : Invocation base) : ∃ answer, FinalRun base call.cpu answer := by
  let c := finalEntry call.cpu
  let t := ScalarMul.RISCV64.reordered c
  have args := call.final_inputs
  obtain ⟨answer, actual⟩ := computed_output t call.final_child_inputs
  have effect : SerialResult t (afterFinal call.cpu) answer := by
    change SerialResult t (execute ScalarMul.RISCV64.program c) answer
    rw [ScalarMul.RISCV64.execute_eq]
    exact status_frame actual
  have link : t.reg 1 = c.reg 1 := by rw [ScalarMul.RISCV64.reorder_effect]; rfl
  have rsp : t.reg 2 = c.reg 2 := by rw [ScalarMul.RISCV64.reorder_effect]; rfl
  have aligned : (base + 148#64).toNat % 2 = 0 := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, call.codeAlign]
    decide +kernel
  have returnAddr : (afterFinal call.cpu).pc = base + 148#64 := by
    rw [effect.pc, link, args.returnLink]
    exact align_link _ aligned
  have status : (afterFinal call.cpu).reg 10 = 0 := by
    change (execute ScalarMul.RISCV64.program c).reg 10 = 0
    rw [ScalarMul.RISCV64.execute_eq, Crypto.RISCV64.reg_put]
    rfl
  exact ⟨answer, ⟨effect, returnAddr, effect.stack.trans (rsp.trans args.stack), status⟩⟩

end Crypto.Ed25519.ScalarReduce.RISCV64
