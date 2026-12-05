import Proofs.P256ModPow.ARMGate

namespace Crypto.P256.ModPow.ARM64

open Crypto.ARM64.Imported

private theorem Registers.chain {s t out : Arm64.State} (first : Registers s t) (second : Registers t out) :
    Registers s out :=
  ⟨second.stack.trans first.stack, second.status.trans first.status, second.result.trans first.result,
    second.exponent.trans first.exponent, second.table.trans first.table, second.counter.trans first.counter⟩

private theorem resources_unchanged {s out : Arm64.State} (k : Registers s out) (mem : out.mem = s.mem) : Updated s out := by
  constructor
  · simp only [baseValue, mem, k.stack]
  · simp only [exponentValue, mem, k.exponent]
  · simp only [tableValue, mem, k.table]
  · simp only [inverseValue, mem, k.table]
  · intro p _; rw [mem]

theorem Updated.chain {s t out : Arm64.State} (stack : t.sp = s.sp)
    (first : Updated s t) (second : Updated t out) : Updated s out := by
  refine ⟨second.base.trans first.base, second.exponent.trans first.exponent,
    second.table.trans first.table, second.inverse.trans first.inverse, ?_⟩
  intro p outside
  refine (second.memory p ?_).trans (first.memory p outside)
  rwa [stack]

def products (s : Arm64.State) : Arm64.State :=
  let squared := ProductSite.square.result s
  let after := branch squared
  if branchTaken squared then ProductSite.multiply.result after else after

structure CompletedProducts (s out : Arm64.State) (bit : Fin 256) : Prop where
  ready : Ready out
  regs : Registers s out
  stable : Updated s out
  pc : out.pc = s.pc + 56#64
  value : accValue out = round (tableValue s) (baseValue s) (exponentValue s) bit.val (accValue s)

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem products_effect (s : Arm64.State) (bit : Fin 256) (initial : Ready s)
    (counter : s.readReg64 .x22 = BitVec.ofNat 64 bit.val) : CompletedProducts s (products s) bit := by
  let sq := ProductSite.square.result s
  have didSquare : ProductResult .square s sq := ProductSite.square.product_effect s initial
  let b := branch sq
  have didBranch : Gate sq b bit := branch_effect sq bit didSquare.ready (didSquare.regs.counter.trans counter)
  have stableBranch : Updated sq b := resources_unchanged didBranch.regs didBranch.memory
  have stable : Updated s b := didSquare.stable.chain didSquare.regs.stack stableBranch
  have regs : Registers s b := didSquare.regs.chain didBranch.regs
  have bitChosen : branchTaken sq = (exponentValue s).testBit bit.val := by
    rw [didBranch.tested, didSquare.stable.exponent]
  have pc : b.pc = if (exponentValue s).testBit bit.val then sq.pc + 16#64 else sq.pc + 36#64 := by
    rw [didBranch.pc, didSquare.stable.exponent]
  have squareValue : accValue b = Crypto.P256.ModMul.referenceValue (tableValue s) (accValue s) (accValue s) :=
    by
      change (Crypto.P256.ModAdd.ARM64.readLimbs b.mem (b.sp + 32#64)).value = _
      rw [didBranch.memory, didBranch.regs.stack]
      exact didSquare.value
  change CompletedProducts s (if branchTaken sq then ProductSite.multiply.result b else b) bit
  rw [bitChosen]
  cases choice : (exponentValue s).testBit bit.val
  · simp only [choice, Bool.false_eq_true, if_false] at pc ⊢
    refine ⟨didBranch.ready, regs, stable, ?_, ?_⟩
    · rw [pc, didSquare.pc, BitVec.add_assoc]; rfl
    · simpa only [round, choice, Bool.false_eq_true, if_false] using squareValue
  · simp only [choice, if_true] at pc ⊢
    let out := ProductSite.multiply.result b
    have didMultiply : ProductResult .multiply b out := ProductSite.multiply.product_effect b didBranch.ready
    refine ⟨didMultiply.ready, regs.chain didMultiply.regs, stable.chain regs.stack didMultiply.stable, ?_, ?_⟩
    · rw [didMultiply.pc, pc, didSquare.pc, BitVec.add_assoc, BitVec.add_assoc]; rfl
    · rw [didMultiply.value]
      change Crypto.P256.ModMul.referenceValue (tableValue b) (accValue b)
        (Crypto.P256.ModAdd.ARM64.readLimbs b.mem (b.sp + 0#64)).value = _
      rw [BitVec.add_zero]
      change Crypto.P256.ModMul.referenceValue (tableValue b) (accValue b) (baseValue b) = _
      rw [stable.table, squareValue, stable.base]
      simp only [round, choice, if_true]

end Crypto.P256.ModPow.ARM64
