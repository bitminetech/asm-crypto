import Proofs.Ed25519ScalarReduce.RISCVUpperMemory

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

open Crypto.Ed25519.ScalarReduce.ARM64 (modulusLimbs order_words)
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute align_link)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModMul.RISCV64 (Inputs SerialResult computed_output constantRegion rightRegion initialModulus
  initialInverse load_limbs_outside read_outside_stack restore_saved)

def afterUpper (s : CPU) := execute ScalarMul.RISCV64.program (upperEntry s)

attribute [local irreducible] upperEntry beforeUpper afterLower ScalarMul.RISCV64.reordered

theorem Invocation.upper_child_inputs {base : Addr} (call : Invocation base) :
    Inputs (ScalarMul.RISCV64.reordered (upperEntry call.cpu)) := by
  let t := ScalarMul.RISCV64.reordered (upperEntry call.cpu)
  have geometry := call.upper_footprint
  have valid := call.upper_regions
  have table := load_limbs_outside t valid.stack (constantRegion t) valid.constants valid.constantsSeparate
    (by change 32 ≤ 40; decide)
  have right := load_limbs_outside t valid.stack (rightRegion t) valid.right valid.rightSeparate
    (by change 32 ≤ 32; decide)
  have inv := read_outside_stack t valid.stack (constantRegion t) valid.constants valid.constantsSeparate 32
    (by change 40 ≤ 40; decide)
  have atTable : readLimbs t.mem (constantRegion t).base = modulusLimbs 0 := by
    rw [geometry.header, ScalarMul.RISCV64.reorder_memory]
    exact pool_words _ _ call.upper_pool_word 0 (by decide)
  have atRight : readLimbs t.mem (rightRegion t).base = modulusLimbs 13 := by
    rw [geometry.right, ScalarMul.RISCV64.reorder_memory]
    exact pool_words _ _ call.upper_pool_word 13 (by decide)
  have atInv : t.mem.read64 ((constantRegion t).base + BitVec.ofNat 64 32) = BitVec.ofNat 64 modulusWords[4]! := by
    rw [geometry.header, ScalarMul.RISCV64.reorder_memory]
    have word := call.upper_pool_word 4
    change (upperEntry call.cpu).mem.read64 ((poolRegion base).base + 0#64 + 32#64) = _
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

structure UpperRun (base : Addr) (cpu : CPU) (answer : Words) : Prop where
  arithmetic : SerialResult (ScalarMul.RISCV64.reordered (upperEntry cpu)) (afterUpper cpu) answer
  cursor : (afterUpper cpu).pc = base + 114#64
  stack : (afterUpper cpu).reg 2 = (localRegion cpu).base
  output : (afterUpper cpu).reg 8 = cpu.reg 11
  pool : (afterUpper cpu).reg 9 = (poolRegion base).base
  status : (afterUpper cpu).reg 10 = 0

theorem Invocation.upper_run {base : Addr} (call : Invocation base) : ∃ answer, UpperRun base call.cpu answer := by
  let c := upperEntry call.cpu
  let t := ScalarMul.RISCV64.reordered c
  have args := call.upper_inputs
  obtain ⟨answer, actual⟩ := computed_output t call.upper_child_inputs
  have effect : SerialResult t (afterUpper call.cpu) answer := by
    change SerialResult t (execute ScalarMul.RISCV64.program c) answer
    rw [ScalarMul.RISCV64.execute_eq]
    exact status_frame actual
  have link : t.reg 1 = c.reg 1 := by rw [ScalarMul.RISCV64.reorder_effect]; rfl
  have rsp : t.reg 2 = c.reg 2 := by rw [ScalarMul.RISCV64.reorder_effect]; rfl
  have r8 : t.reg 8 = c.reg 8 := by rw [ScalarMul.RISCV64.reorder_effect]; rfl
  have r9 : t.reg 9 = c.reg 9 := by rw [ScalarMul.RISCV64.reorder_effect]; rfl
  have aligned : (base + 114#64).toNat % 2 = 0 := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, call.codeAlign]
    decide +kernel
  have returnAddr : (afterUpper call.cpu).pc = base + 114#64 := by
    rw [effect.pc, link, args.returnLink]
    exact align_link _ aligned
  have status : (afterUpper call.cpu).reg 10 = 0 := by
    change (execute ScalarMul.RISCV64.program c).reg 10 = 0
    rw [ScalarMul.RISCV64.execute_eq, Crypto.RISCV64.reg_put]
    rfl
  have out := restore_saved t (afterUpper call.cpu) answer call.upper_regions effect (8, 0) (by decide)
  have pool := restore_saved t (afterUpper call.cpu) answer call.upper_regions effect (9, 1) (by decide)
  exact ⟨answer, ⟨effect, returnAddr, effect.stack.trans (rsp.trans args.stack),
    out.trans (r8.trans args.output), pool.trans (r9.trans args.pool), status⟩⟩

end Crypto.Ed25519.ScalarReduce.RISCV64
