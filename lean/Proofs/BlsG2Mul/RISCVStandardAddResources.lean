import Proofs.BlsG2Mul.RISCVStandardContext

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

structure Nested (c : Invocation base) (s : CPU) extends Current c s where
  sp : s.reg 2 = work c.cpu
  aligned : (s.reg 1).toNat % 2 = 0

structure AddReady (c : Invocation base) (s : CPU) (src dst : Slot) (q r : G2) extends Nested c s where
  pc : s.pc = addBase c.cpu.pc
  left : s.reg 10 = src.addr c.cpu
  right : s.reg 11 = Slot.selected.addr c.cpu ∨ s.reg 11 = (infinityRegion c.cpu).base
  target : s.reg 12 = dst.addr c.cpu
  different : dst ≠ src
  other : dst ≠ .selected
  x : Holds s.mem (src.addr c.cpu) q
  y : Holds s.mem (s.reg 11) r

theorem Nested.stack (n : Nested c s) : BlsG2Add.RISCV64.stackRegion s = childStack c.cpu := by
  change Region.mk (s.reg 2-2624#64) 2624 = Region.mk (c.cpu.reg 2-3312#64+0#64) 2624
  rw [n.sp,work]
  congr 1
  bv_omega

theorem Nested.alignedSp (n : Nested c s) : (s.reg 2).toNat % 16 = 0 := by
  rw [n.sp]
  exact c.work_aligned

theorem Nested.inside (n : Nested c s) (p : Word)
    (h : (BlsG2Add.RISCV64.stackRegion s).Contains p) : (stackRegion c.cpu).Contains p :=
  c.childStack_inside p (n.stack ▸ h)

variable {src dst : Slot} {q r : G2}

def AddReady.resources (h : AddReady c s src dst q r) : BlsG2Add.RISCV64.Caller (addBase c.cpu.pc) := by
  let input (b : Bool) := if b then s.reg 11 else src.addr c.cpu
  have inputs (b : Bool) :
      BlsG2Add.source (BlsG2Add.RISCV64.layout s) b = input b := by
    cases b
    · exact h.left
    · rfl
  have out : (BlsG2Add.RISCV64.layout s).destination = dst.addr c.cpu := h.target
  have valid (b : Bool) : (pointRegion (input b)).Valid := by
    cases b
    · exact c.valid src
    · change (pointRegion (s.reg 11)).Valid
      rcases h.right with eq|eq <;> rw [eq]
      · exact c.selected_valid
      · exact c.infinityValid
  have sep (b : Bool) : (dst.region c.cpu).Disjoint (pointRegion (input b)) := by
    cases b
    · exact c.apart dst _ h.different
    · change (dst.region c.cpu).Disjoint (pointRegion (s.reg 11))
      rcases h.right with eq|eq <;> rw [eq]
      · exact c.apart dst _ h.other
      · exact c.slot_away dst c.outInfinity c.stackInfinity
  have sepStack (b : Bool) : (childStack c.cpu).Disjoint (pointRegion (input b)) := by
    cases b
    · exact c.child_slot src
    · change (childStack c.cpu).Disjoint (pointRegion (s.reg 11))
      rcases h.right with eq|eq <;> rw [eq]
      · exact c.childStack_selected
      · exact fun p hit => c.stackInfinity p ⟨c.childStack_inside _ hit.1,hit.2⟩
  have readable (b : Bool) : BlsG2Add.RISCV64.ReadWindow (pointRegion (input b)) c.cpu.mem := by
    cases b
    · exact c.slot_read src
    · change BlsG2Add.RISCV64.ReadWindow (pointRegion (s.reg 11)) _
      rcases h.right with eq|eq <;> rw [eq]
      · exact c.slot_read .selected
      · exact c.readInfinity
  have align (b : Bool) : (input b).toNat % 8 = 0 := by
    cases b
    · exact c.aligned_slot src
    · change (s.reg 11).toNat % 8 = 0
      rcases h.right with eq|eq <;> rw [eq]
      · exact c.aligned_slot .selected
      · exact c.infinityAligned
  have inside := h.toNested.inside
  have apc : s.pc = (addAnchor c.cpu).pc := h.pc
  have cpuPC : (BlsG2Add.RISCV64.doubleAnchor s).pc = (doubleAnchor c.cpu).pc := by
    simp only [doubleAnchor, BlsG2Add.RISCV64.doubleAnchor, apc]
  have one : BlsG2Add.RISCV64.oneRegion s = oneRegion c.cpu := by
    unfold oneRegion BlsG2Add.RISCV64.oneRegion
    rw [apc]
  have table (op : BlsFp2MulStandard.Operation) :
      BlsG2Add.RISCV64.arithmeticPool s op = arithmeticPool c.cpu op := by
    change BlsG2Double.RISCV64.arithmeticPool (BlsG2Add.RISCV64.doubleAnchor s) op =
      BlsG2Double.RISCV64.arithmeticPool (doubleAnchor c.cpu) op
    cases op <;> simp only [BlsG2Double.RISCV64.arithmeticPool,
      BlsFp2MulStandard.RISCV64.constants, BlsG2Double.RISCV64.anchor, cpuPC]
  have pool : BlsG2Add.RISCV64.poolRegion s = poolRegion c.cpu := table .multiply
  have addr (i : BlsG2Add.RISCV64.Image) : i.addr s = i.addr (addAnchor c.cpu) := add_image_addr apc i
  have loc (i : BlsG2Add.RISCV64.Image) : BlsG2Add.RISCV64.extent s i = extent c.cpu (.add i) := by
    unfold BlsG2Add.RISCV64.extent
    rw [addr i]
    rfl
  have placement : BlsG2Add.RISCV64.Placed s s := by
    constructor
    · intro i
      rw [addr i]
      exact h.placed.loaded.bytes (.add i)
    · intro i
      rw [addr i]
      exact h.placed.exec (.add i)
    · intro i
      rw [addr i]
      exact h.placed.even (.add i)
  refine {
    cpu := s, pc := h.pc, placed := placement
    codeValid := fun i => by rw [loc i]; exact c.codeValid (.add i)
    stackValid := by
      rw [h.stack,childStack]
      exact Crypto.BlsFp12Conjugate.slice_valid _ _ _ c.stackValid (by change _ ≤ 3312; decide) (by decide)
    outputValid := by rw [out]; exact c.valid dst
    stackOutput := by
      rw [out]
      exact fun p hit => c.child_slot dst p ⟨h.stack ▸ hit.1,hit.2⟩
    stackCode := fun i p hit => c.stackCode (.add i) p ⟨inside p hit.1,loc i ▸ hit.2⟩
    outCode := fun i => by rw [loc i,out]; exact c.slot_away dst (c.outCode (.add i)) (c.stackCode (.add i))
    stackPool := by rw [pool]; exact fun p hit => c.stackPool p ⟨inside p hit.1,hit.2⟩
    outPool := by rw [pool,out]; exact c.slot_away dst c.outPool c.stackPool
    poolValid := by rw [pool]; exact c.poolValid
    readPool := by rw [pool]; exact fun o a f => h.grants _ (c.readPool o a f)
    arithmeticValid := fun op => by rw [table]; exact c.arithmeticValid op
    stackArithmetic := fun op => by rw [table]; exact fun p hit => c.stackArithmetic op p ⟨inside p hit.1,hit.2⟩
    outArithmetic := fun op => by rw [table,out]; exact c.slot_away dst (c.outArithmetic op) (c.stackArithmetic op)
    readArithmetic := fun op => by rw [table]; exact fun o a f => h.grants _ (c.readArithmetic op o a f)
    arithmeticModulus := fun op => by rw [table]; exact h.toCurrent.pool.arithmetic op
    modulusMatches := by rw [pool]; exact h.toCurrent.pool.words
    inverseMatches := by rw [pool]; exact h.toCurrent.pool.inverse
    readStack := by
      rw [h.stack,childStack]
      exact fun o a f => h.grants _ (read_slice c.readStack _ _ (by decide) (by change _ ≤ 3312; decide) o a f)
    writeStack := by
      rw [h.stack,childStack]
      exact fun o a f => h.grants _ (write_slice c.writeStack _ _ (by decide) (by change _ ≤ 3312; decide) o a f)
    writeOutput := by rw [out]; exact fun o a f => h.grants _ (c.slot_write dst o a f)
    outputAligned := by rw [out]; exact c.aligned_slot dst
    stackAligned := h.toNested.alignedSp
    returnAligned := h.aligned
    sourceValid := fun b => by rw [inputs]; exact valid b
    disjoint := fun b => by rw [inputs,out]; exact sep b
    stackSource := fun b => by rw [inputs,h.stack]; exact sepStack b
    readSource := fun b => by rw [inputs]; exact fun o a f => h.grants _ (readable b o a f)
    sourceAligned := fun b => by rw [inputs]; exact align b
    canonical := by
      intro b i
      unfold BlsG2Add.inputValue BlsG2Add.inputSlot
      rw [inputs]
      cases b
      · exact h.x.canonical i
      · exact h.y.canonical i
    oneValid := by rw [one]; exact c.oneValid
    stackOne := by rw [one]; exact fun p hit => c.stackOne p ⟨inside p hit.1,hit.2⟩
    outOne := by rw [one,out]; exact c.slot_away dst c.outOne c.stackOne
    readOne := by rw [one]; exact fun o a f => h.grants _ (c.readOne o a f)
    oneMatches := by rw [one]; exact h.toCurrent.one
    fetchSuffix := h.toCurrent.padding.addition }

#print axioms AddReady.resources
end Crypto.BlsG2Mul.Standard.RISCV64
