import Proofs.BlsG2Mul.RISCVStandardAddResources

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.BlsG2Double.RISCV64 (read_slice write_slice)
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.Baseline (Region)
open EthLib.Cryptography.Bls (G1 G2)

variable {base : Word} {c : Invocation base} {s : CPU}

structure DoubleReady (c : Invocation base) (s : CPU) (q : G2) extends Nested c s where
  pc : s.pc = doubleBase c.cpu.pc
  left : s.reg 10 = Slot.acc.addr c.cpu
  target : s.reg 11 = Slot.result.addr c.cpu
  x : Holds s.mem (Slot.acc.addr c.cpu) q

variable {q : G2}

theorem Nested.smallStack (h : Nested c s) :
    BlsG2Double.RISCV64.stackRegion s = slice (stackRegion c.cpu) 1168 896 := by
  change Region.mk (s.reg 2-896#64) 896 = Region.mk (c.cpu.reg 2-2752#64+1168#64) 896
  rw [h.sp,work]
  congr 1
  bv_omega

theorem Nested.subset (h : Nested c s) (p : Word) (hit : (BlsG2Double.RISCV64.stackRegion s).Contains p) :
    (childStack c.cpu).Contains p := by
  have valid := c.stackValid
  have loc := Crypto.BlsFp12Conjugate.slice_inside _ 1168 896 valid (by change _ ≤ 2752; decide)
    (by decide) p (by rw [← h.smallStack]; exact hit)
  rw [h.smallStack] at hit
  change (c.cpu.reg 2-2752#64+0#64).toNat ≤ p.toNat ∧ p.toNat < (c.cpu.reg 2-2752#64+0#64).toNat + 2064
  change (c.cpu.reg 2-2752#64).toNat ≤ p.toNat ∧ _ at loc
  change _ ∧ p.toNat < (c.cpu.reg 2-2752#64+1168#64).toNat + 896 at hit
  rw [BitVec.add_zero]
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by
    change (c.cpu.reg 2-2752#64).toNat+2752 ≤ 2^64 at valid
    change (c.cpu.reg 2-2752#64).toNat+1168 < 2^64
    omega)] at hit
  exact ⟨loc.1, hit.2⟩

def DoubleReady.resources (h : DoubleReady c s q) : BlsG2Double.RISCV64.Caller (doubleBase c.cpu.pc) := by
  have src : (BlsG2Double.RISCV64.layout s).source = Slot.acc.addr c.cpu := h.left
  have out : (BlsG2Double.RISCV64.layout s).destination = Slot.result.addr c.cpu := h.target
  have inside (p : Word) (hit : (BlsG2Double.RISCV64.stackRegion s).Contains p) :
      (stackRegion c.cpu).Contains p := c.childStack_inside p (h.subset p hit)
  have cpuPC : s.pc = (doubleAnchor c.cpu).pc := h.pc.trans (double_location _).symm
  have table (op : BlsFp2MulStandard.Operation) :
      BlsG2Double.RISCV64.arithmeticPool s op = arithmeticPool c.cpu op := by
    change BlsG2Double.RISCV64.arithmeticPool s op =
      BlsG2Double.RISCV64.arithmeticPool (doubleAnchor c.cpu) op
    cases op <;> simp only [BlsG2Double.RISCV64.arithmeticPool,
      BlsFp2MulStandard.RISCV64.constants, BlsG2Double.RISCV64.anchor, cpuPC]
  have pool : BlsG2Double.RISCV64.poolRegion s = poolRegion c.cpu := table .multiply
  have addr (i : BlsG2Double.RISCV64.Image) : i.addr s = i.addr (doubleAnchor c.cpu) := double_image_addr cpuPC i
  have loc (i : BlsG2Double.RISCV64.Image) : BlsG2Double.RISCV64.extent s i = extent c.cpu (.add (.child i)) := by
    unfold BlsG2Double.RISCV64.extent
    rw [addr i]
    rfl
  have placement : BlsG2Double.RISCV64.Placed s s := by
    constructor
    · intro i
      rw [addr i]
      exact h.placed.loaded.bytes (.add (.child i))
    · intro i
      rw [addr i]
      exact h.placed.exec (.add (.child i))
    · intro i
      rw [addr i]
      exact h.placed.even (.add (.child i))
  refine {
    cpu := s, pc := h.pc, placed := placement
    codeValid := fun i => by rw [loc i]; exact c.codeValid (.add (.child i))
    stackValid := by
      rw [h.smallStack]
      exact Crypto.BlsFp12Conjugate.slice_valid _ _ _ c.stackValid (by change _ ≤ 2752; decide) (by decide)
    outputValid := by rw [out]; exact c.valid Slot.result
    stackOutput := by
      rw [out]
      exact fun p hit => c.child_slot Slot.result p ⟨h.subset p hit.1,hit.2⟩
    stackCode := fun i p hit => c.stackCode (.add (.child i)) p ⟨inside p hit.1,loc i ▸ hit.2⟩
    outCode := fun i => by rw [loc i,out]; exact c.slot_away Slot.result (c.outCode (.add (.child i))) (c.stackCode (.add (.child i)))
    stackPool := by rw [pool]; exact fun p hit => c.stackPool p ⟨inside p hit.1,hit.2⟩
    outPool := by rw [pool,out]; exact c.slot_away Slot.result c.outPool c.stackPool
    poolValid := by rw [pool]; exact c.poolValid
    readPool := by rw [pool]; exact fun o a f => h.grants _ (c.readPool o a f)
    arithmeticValid := fun op => by rw [table]; exact c.arithmeticValid op
    stackArithmetic := fun op => by rw [table]; exact fun p hit => c.stackArithmetic op p ⟨inside p hit.1,hit.2⟩
    outArithmetic := fun op => by rw [table,out]; exact c.slot_away Slot.result (c.outArithmetic op) (c.stackArithmetic op)
    readArithmetic := fun op => by rw [table]; exact fun o a f => h.grants _ (c.readArithmetic op o a f)
    arithmeticModulus := fun op => by rw [table]; exact h.toCurrent.pool.arithmetic op
    modulusMatches := by rw [pool]; exact h.toCurrent.pool.words
    inverseMatches := by rw [pool]; exact h.toCurrent.pool.inverse
    readStack := by
      rw [h.smallStack]
      exact fun o a f => h.grants _ (read_slice c.readStack _ _ (by decide) (by change _ ≤ 2752; decide) o a f)
    writeStack := by
      rw [h.smallStack]
      exact fun o a f => h.grants _ (write_slice c.writeStack _ _ (by decide) (by change _ ≤ 2752; decide) o a f)
    writeOutput := by rw [out]; exact fun o a f => h.grants _ (c.slot_write Slot.result o a f)
    outputAligned := by rw [out]; exact c.aligned_slot Slot.result
    stackAligned := h.toNested.alignedSp
    returnAligned := h.aligned
    sourceValid := by rw [src]; exact c.acc_valid
    aliases := by rw [out,src]; exact c.apart .result .acc (by decide)
    stackSource := by rw [src]; exact fun p hit => c.childStack_acc p ⟨h.subset p hit.1,hit.2⟩
    readSource := by rw [src]; exact fun o a f => h.grants _ (c.slot_read .acc o a f)
    sourceAligned := by rw [src]; exact c.aligned_slot .acc
    canonical := by
      intro i
      unfold BlsG2Double.inputValue BlsG2Double.inputSlot
      rw [src]
      exact h.x.canonical i
    fetchSuffix := h.toCurrent.padding.doubling }

#print axioms DoubleReady.resources
end Crypto.BlsG2Mul.Standard.RISCV64
