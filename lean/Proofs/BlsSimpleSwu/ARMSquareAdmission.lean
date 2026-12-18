import Proofs.BlsSimpleSwu.ARMLayout
import Proofs.BlsFp2SquareStandard.ARMEqual

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp2Mul (pairRegion)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice)
open Crypto.BlsFp2SquareStandard.ARM64 (LocalInvocation stack)
open Crypto.BlsFp2SquareStandard.ARM64 renaming layout → squareLayout

inductive Square where
  | input | scaled

def Square.site : Square → CallSite
  | .input => .squareU
  | .scaled => .squareZ

def Square.source : Square → Operand
  | .input => .input
  | .scaled => .work 1

def Square.target : Square → Fin 9
  | .input => 0
  | .scaled => 2

theorem Square.separate (op : Square) : Operand.work op.target ≠ op.source := by
  cases op <;> decide

variable {base : Address} {s : State} {op : Square}

structure SquareReady (base : Address) (origin current : State) (op : Square) : Prop extends
    LocalState base origin current op.site.start where
  canonical : reduced (read (layout base origin) current.mem op.source)

structure SquareGeometry (base : Address) (origin e : State) (op : Square) : Prop where
  arg : (squareLayout e).input = op.source.addr (layout base origin)
  dest : (squareLayout e).output = (Operand.work op.target).addr (layout base origin)
  scratch : stack e = childArea origin 320

theorem square_geometry {origin : State} (p : SquareReady base origin s op) :
    SquareGeometry base origin (entered op.site s) op := by
  have call := entered_effect op.site base s p.cursor.pc
  constructor
  · change (entered op.site s).readReg64 .x0 = _
    rw [call.first]
    cases op
    · exact p.cursor.inputPointer
    · exact congrArg (· + 96#64) p.cursor.stack
  · change (entered op.site s).readReg64 .x1 = _
    rw [call.second]
    cases op
    · change s.sp = workingStack origin + 0#64
      rw [p.cursor.stack, BitVec.add_zero]
    · exact congrArg (· + 192#64) p.cursor.stack
  · rw [stack, call.stack, p.cursor.stack, ← child_base origin _ (by decide : 320 ≤ 1456)]
    rfl

def squareInvocation (c : Invocation base) (p : SquareReady base c.cpu s op) : LocalInvocation (squareAt base) := by
  let e := entered op.site s
  let l := layout base c.cpu
  have v := layout_valid c
  have call := entered_effect op.site base s p.cursor.pc
  have geo := square_geometry p
  have ctx := (LocalState.call (site := op.site) p.toLocalState).2
  have src : pairRegion (squareLayout e).input = op.source.region l := by
    rw [geo.arg, Operand.area l op.source]; rfl
  have dst : pairRegion (squareLayout e).output = (Operand.work op.target).region l := by
    rw [geo.dest, Operand.area l (.work op.target)]; rfl
  have child (a : Address) (m : (stack e).Contains a) : (frame c.cpu).Contains a :=
    local_inside c 1136 320 (by decide) (show (childArea c.cpu 320).Contains a from geo.scratch ▸ m)
  have dest (a : Address) (m : (pairRegion (squareLayout e).output).Contains a) : (frame c.cpu).Contains a :=
    slot_inside c op.target (dst ▸ m)
  have align : e.spAligned = true := by
    change (e.sp &&& 15#64 == 0#64) = true
    rw [call.stack, p.cursor.stack, working_aligned c]
    rfl
  refine {
    cpu := e
    pc := by rw [call.pc]; cases op <;> rfl
    live := call.live.trans p.cursor.live
    map := fun i => ctx.loaded (.square i)
    codesValid := fun i => c.validCode (.square i)
    inputValid := src.symm ▸ Operand.valid v op.source
    outputValid := dst.symm ▸ Operand.valid v (.work op.target)
    stackValid := geo.scratch.symm ▸ local_valid c 1136 320 (by decide)
    poolValid := fun op => c.validLiteral (.square op)
    stackInput := by
      rw [geo.scratch, src]
      exact fun a h => Operand.apart v op.source a ⟨child_inside c 320 (by decide) h.1, h.2⟩
    stackOutput := by
      rw [geo.scratch, dst]
      exact fun a h => Operand.apart v (.work op.target) a ⟨child_inside c 320 (by decide) h.1, h.2⟩
    stackCode := fun i a h => c.separated a (.inr (child a h.1)) (.inr (.inl ⟨.square i, h.2⟩))
    outputCode := fun i a h => c.separated a (.inr (dest a h.1)) (.inr (.inl ⟨.square i, h.2⟩))
    stackPool := fun op a h => c.separated a (.inr (child a h.1)) (.inr (.inr ⟨.square op, h.2⟩))
    outputPool := fun op a h => c.separated a (.inr (dest a h.1)) (.inr (.inr ⟨.square op, h.2⟩))
    shares := by
      rw [dst, src]
      exact Operand.distinct v op.separate
    readInput := by rw [src]; exact operand_read c ctx op.source
    writeOutput := fun a h => ctx.write a (c.writeFrame a (dest a h))
    readStack := fun a h => ctx.read a (c.readFrame a (child a h))
    writeStack := fun a h => ctx.write a (c.writeFrame a (child a h))
    readPool := fun op a h => ctx.read a (c.readLiteral (.square op) a h)
    inputCanonical := ?_
    modulus := ?_
    inverse := ?_
    spAligned := align
    saveAligned := BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq align) (by decide)
    leafAligned := ?_
    returnAligned := by rw [call.link]; exact child_return_aligned c op.site
    inputAligned := by rw [geo.arg]; exact operand_aligned c op.source
    outputAligned := by rw [geo.dest]; exact operand_aligned c (.work op.target) }
  · rw [call.memory, geo.arg]
    exact p.canonical
  · intro op
    have width : 48 ≤ (literalArea base (.square op)).bytes := by
      cases op <;> first | change 48 ≤ 48; decide | change 48 ≤ 56; decide
    exact (ctx.literal_words c (.square op) width).trans (c.constants.squareModulus op)
  · exact (ctx.literal_word c (.square .multiply) 48 (by change 56 ≤ 56; decide)).trans
      (c.constants.mulInverse (.square .multiply) (by simp))
  · change (e.sp - 320#64) &&& 15#64 = 0#64
    exact BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq align) (by decide)

#print axioms Square.separate
#print axioms square_geometry

end Crypto.BlsSimpleSwu.ARM64
