import Proofs.BlsG2Mul.ARMGeometry

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Mul.ARM64
open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.Baseline (Region)
open EthLib.Cryptography.Bls (G1 G2)

variable {base : Word} {c : Invocation base} {s : State}

structure Nested (c : Invocation base) (s : State) extends Current c s where
  sp : s.sp = work c.cpu
  aligned : (s.readReg64 .lr).toNat % 4 = 0
  live : s.status = .Running

structure AddReady (c : Invocation base) (s : State) (src dst : Slot) (q r : G2) extends Nested c s where
  pc : s.pc = addBase base
  left : s.readReg64 .x0 = src.addr c.cpu
  right : s.readReg64 .x1 = Slot.selected.addr c.cpu
  target : s.readReg64 .x2 = dst.addr c.cpu
  different : dst ≠ src
  other : dst ≠ .selected
  x : Holds s.mem (src.addr c.cpu) q
  y : Holds s.mem (Slot.selected.addr c.cpu) r

theorem Nested.stack (n : Nested c s) : BlsG2Add.ARM64.stackRegion s = childStack c.cpu := by
  change Region.mk (s.sp-2048#64) 2048 = Region.mk (c.cpu.sp-2720#64+0#64) 2048
  rw [n.sp,work]
  congr 1
  bv_omega

theorem Nested.alignedSp (n : Nested c s) : s.spAligned = true := by
  change ((s.sp &&& 15#64) == 0#64) = true
  rw [n.sp,c.work_aligned]
  rfl

theorem Nested.inside (n : Nested c s) (p : Word)
    (h : (BlsG2Add.ARM64.stackRegion s).Contains p) : (stackRegion c.cpu).Contains p :=
  c.childStack_inside p (n.stack ▸ h)

variable {src dst : Slot} {q r : G2}

def AddReady.resources (h : AddReady c s src dst q r) : BlsG2Add.ARM64.Resources (addBase base) := by
  let input (b : Bool) := if b then Slot.selected else src
  have inputs (b : Bool) :
      BlsG2Add.source (BlsG2Add.ARM64.layout s) b = (input b).addr c.cpu := by
    cases b
    · exact h.left
    · exact h.right
  have out : (BlsG2Add.ARM64.layout s).destination = dst.addr c.cpu := h.target
  have sep (b : Bool) : dst ≠ input b := by cases b; exact h.different; exact h.other
  refine {
    cpu := s, pc := h.pc, live := h.live
    code := fun i => h.images (.child i)
    codeValid := fun i => c.codeValid (.child i)
    poolValid := c.poolValid, squaredValid := c.squaredValid
    stackValid := by rw [h.stack]; exact c.childStack_valid
    sourceValid := fun b => by rw [inputs]; exact c.valid (input b)
    outputValid := by rw [out]; exact c.valid dst
    disjoint := fun b => by rw [inputs,out]; exact c.apart dst _ (sep b)
    stackSource := fun b => by rw [inputs,h.stack]; exact c.child_slot _
    stackOutput := by rw [out,h.stack]; exact c.child_slot _
    stackPool := fun p hit => c.stackPool p ⟨h.inside p hit.1,hit.2⟩
    stackSquared := fun p hit => c.stackSquared p ⟨h.inside p hit.1,hit.2⟩
    stackCode := fun i p hit => c.stackCode (.child i) p ⟨h.inside p hit.1,hit.2⟩
    outPool := by rw [out]; exact c.slot_away dst c.outPool c.stackPool
    outSquared := by rw [out]; exact c.slot_away dst c.outSquared c.stackSquared
    outCode := fun i => by rw [out]; exact c.slot_away dst (c.outCode (.child i)) (c.stackCode (.child i))
    readSource := fun b p hit => h.context.readable _ _ (c.slot_read (input b) p (by rw [inputs] at hit; exact hit))
    readPool := fun p hit => h.context.readable _ _ (c.readPool p hit)
    readSquared := fun p hit => h.context.readable _ _ (c.readSquared p hit)
    readStack := fun p hit => h.context.readable _ _ (c.readStack p (h.inside p hit))
    writeStack := fun p hit => h.context.writable _ _ (c.writeStack p (h.inside p hit))
    writeOutput := fun p hit => h.context.writable _ _ (c.slot_write dst p (by rw [out] at hit; exact hit))
    aligned := h.alignedSp, alignedReturn := h.aligned
    alignedSource := fun b => by rw [inputs]; exact c.aligned_slot _
    alignedOutput := by rw [out]; exact c.aligned_slot _
    canonical := by
      intro b i
      unfold BlsG2Add.inputValue BlsG2Add.inputSlot
      rw [inputs]
      cases b
      · exact h.x.canonical i
      · exact h.y.canonical i
    modulusMatches := h.context.modulus, inverseMatches := h.context.inverse
    squaredMatches := h.context.squared, alignedBase := c.aligned_add
    squarePoolValid := c.squarePoolValid
    stackSquarePool := fun i p hit => c.stackSquarePool i p ⟨h.inside p hit.1,hit.2⟩
    outSquarePool := fun i => by rw [out]; exact c.slot_away dst (c.outSquarePool i) (c.stackSquarePool i)
    readSquarePool := fun i p hit => h.context.readable _ _ (c.readSquarePool i p hit)
    squareModuli := h.context.squareModulus, squareInverse := h.context.squareInv
    oneValid := by rw [add_pool]; exact c.oneValid
    stackOne := by rw [add_pool]; exact fun p hit => c.stackOne p ⟨h.inside p hit.1,hit.2⟩
    outOne := by rw [add_pool,out]; exact c.slot_away dst c.outOne c.stackOne
    readOne := by rw [add_pool]; exact fun p hit => h.context.readable _ _ (c.readOne p hit)
    oneMatches := by rw [add_pool]; exact h.one }

#print axioms AddReady.resources
end Crypto.BlsG2Mul.ARM64
