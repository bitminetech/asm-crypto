import Proofs.Secp256k1ModPow.ARMGate

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.P256.ModPow (round)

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
  · intro p _ _; rw [mem]

theorem Updated.chain {s t out : Arm64.State} (stack : t.sp = s.sp)
    (first : Updated s t) (second : Updated t out) : Updated s out := by
  refine ⟨second.base.trans first.base, second.exponent.trans first.exponent,
    second.table.trans first.table, second.inverse.trans first.inverse, ?_⟩
  intro p outside spare
  refine (second.memory p ?_ ?_).trans (first.memory p outside spare) <;> rwa [stack]

open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)

abbrev spareValue (s : Arm64.State) := (readLimbs s.mem (s.sp + 64#64)).value

def savedSquare (s : Arm64.State) := runDecoded saveSquare (ProductSite.square.result s)

private theorem reduced_value {m : Nat} (positive : 0 < m) (a b : Nat) :
    Crypto.P256.ModMul.referenceValue m a b < m := by
  have pos : 0 < (m : Int) := by exact_mod_cast positive
  let product := (a : Int) * b * Crypto.P256.ModMul.radix.gcdA m
  exact (Int.toNat_lt (Int.emod_nonneg product pos.ne')).mpr (Int.emod_lt_of_pos product pos)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem square_effect (s : Arm64.State) (initial : Ready s) :
    ProductResult .square s (savedSquare s) ∧ spareValue (savedSquare s) = accValue (savedSquare s) := by
  let site := ProductSite.square
  let t := site.result s
  let out := savedSquare s
  obtain ⟨w, written, value, pc, status, stack, regs⟩ := site.serial_product s (site.operands s initial)
  have kept : Registers s t :=
    ⟨stack, status, regs ⟨0, by decide⟩, regs ⟨1, by decide⟩, regs ⟨2, by decide⟩, regs ⟨3, by decide⟩⟩
  have wr : t.mem = writeLimbs s.mem (s.sp + 64#64) w := written
  have val : w.value = Crypto.P256.ModMul.referenceValue (tableValue s) (accValue s) (accValue s) := value
  have stable := square_update s t initial w kept wr
  have ready := square_ready s t initial w kept wr stable
  have moved : Copied t out .sp .sp 32 64 :=
    copy_effect t .sp .sp 32 64 (by decide) ready.squareReads ready.accWrites
  have k : Registers t out :=
    ⟨moved.stack, moved.status, moved.saved ⟨1, by decide⟩, moved.saved ⟨2, by decide⟩,
      moved.saved ⟨3, by decide⟩, moved.saved ⟨4, by decide⟩⟩
  have read : readLimbs t.mem (t.sp + 64#64) = w := by
    rw [wr, kept.stack, limbs_written]
  have write : out.mem = writeLimbs t.mem (t.sp + 32#64) w := by
    rw [← read]
    exact moved.memory
  have same := transfer_update t out ready w k write
  have reduced : w.value < tableValue t := by
    rw [val, stable.table]
    exact reduced_value initial.modulo.positive _ _
  have count : out.pc = s.pc + 44#64 := by
    rw [moved.pc, show t.pc = s.pc + 20#64 from pc, BitVec.add_assoc]
    rfl
  have result : accValue out = w.value := by
    unfold accValue
    rw [write, k.stack, limbs_written]
  refine ⟨⟨updated_ready t out ready w k write same reduced, kept.chain k,
    stable.chain kept.stack same, count, result.trans val⟩, ?_⟩
  have unchanged := limbs_preserved t.mem (accRegion t.sp) (squareRegion t.sp) w 0
    (by change 32 ≤ 32; decide) (by change 32 ≤ 32; decide)
    ready.layout.accValid ready.layout.squareValid (fun p h => ready.layout.squareAcc p ⟨h.2, h.1⟩)
  simp only [accRegion, squareRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at unchanged
  change spareValue out = accValue out
  unfold spareValue
  rw [write, k.stack, unchanged, read, result]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem multiply_effect (s : Arm64.State) (initial : Ready s) (same : spareValue s = accValue s) :
    ProductResult .multiply s (ProductSite.multiply.result s) := by
  let site := ProductSite.multiply
  let out := site.result s
  obtain ⟨w, memory, value, pc, status, stack, regs⟩ := site.serial_product s (site.operands s initial)
  have kept : Registers s out :=
    ⟨stack, status, regs ⟨0, by decide⟩, regs ⟨1, by decide⟩, regs ⟨2, by decide⟩, regs ⟨3, by decide⟩⟩
  have wr : out.mem = writeLimbs s.mem (s.sp + 32#64) w := memory
  have val : w.value = Crypto.P256.ModMul.referenceValue (tableValue s) (spareValue s)
      (readLimbs s.mem (s.sp + site.rightOffset.zeroExtend 64)).value := value
  rw [same] at val
  have stable := transfer_update s out initial w kept wr
  have reduced : w.value < tableValue s := by
    rw [val]
    exact reduced_value initial.modulo.positive _ _
  refine ⟨updated_ready s out initial w kept wr stable reduced, kept, stable, pc, ?_⟩
  change (readLimbs out.mem (out.sp + 32#64)).value = _
  rw [wr, kept.stack, limbs_written, val]

def products (s : Arm64.State) : Arm64.State :=
  let squared := savedSquare s
  let after := branch squared
  if branchTaken squared then ProductSite.multiply.result after else after

structure CompletedProducts (s out : Arm64.State) (bit : Fin 256) : Prop where
  ready : Ready out
  regs : Registers s out
  stable : Updated s out
  pc : out.pc = s.pc + 80#64
  value : accValue out = round (tableValue s) (baseValue s) (exponentValue s) bit.val (accValue s)

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem products_effect (s : Arm64.State) (bit : Fin 256) (initial : Ready s)
    (counter : s.readReg64 .x22 = BitVec.ofNat 64 bit.val) : CompletedProducts s (products s) bit := by
  let sq := savedSquare s
  have didSquare : ProductResult .square s sq := (square_effect s initial).1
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
    have same : spareValue b = accValue b := by
      unfold spareValue accValue
      rw [didBranch.memory, didBranch.regs.stack]
      exact (square_effect s initial).2
    have didMultiply : ProductResult .multiply b out := multiply_effect b didBranch.ready same
    refine ⟨didMultiply.ready, regs.chain didMultiply.regs, stable.chain regs.stack didMultiply.stable, ?_, ?_⟩
    · rw [didMultiply.pc, pc, didSquare.pc, BitVec.add_assoc, BitVec.add_assoc]; rfl
    · rw [didMultiply.value]
      change Crypto.P256.ModMul.referenceValue (tableValue b) (accValue b)
        (Crypto.P256.ModAdd.ARM64.readLimbs b.mem (b.sp + 0#64)).value = _
      rw [BitVec.add_zero]
      change Crypto.P256.ModMul.referenceValue (tableValue b) (accValue b) (baseValue b) = _
      rw [stable.table, squareValue, stable.base]
      simp only [round, choice, if_true]

end Crypto.Secp256k1.ModPow.ARM64
