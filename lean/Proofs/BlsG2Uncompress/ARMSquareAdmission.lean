import Proofs.BlsG2Uncompress.ARMChild
import Proofs.BlsFp2SquareStandard.ARMEqual

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp2Mul (pairRegion)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice)
open Crypto.BlsFp2SquareStandard.ARM64 (LocalInvocation layout stack)

variable {base : Address} {s : State} {x : Element}

structure SquareGeometry (origin e : State) : Prop where
  arg : (layout e).input = (xArea origin).base
  dest : (layout e).output = (zArea origin).base
  scratch : stack e = regionSlice (frame origin) 1008 320

theorem square_geometry {origin : State} (p : Parsed base origin s x) :
    SquareGeometry origin (entered .square s) := by
  have call := entered_effect .square base s p.cursor.pc
  constructor
  · change (entered .square s).readReg64 .x0 = _
    rw [call.first, x_base]
    exact p.cursor.stack
  · change (entered .square s).readReg64 .x1 = _
    rw [call.second, z_base]
    exact congrArg (· + 192#64) p.cursor.stack
  · rw [stack, call.stack, p.cursor.stack, workingStack, BitVec.sub_sub, frame,
      stackRegion_slice _ _ _ _ (by decide)]
    rfl

def squareInvocation (c : Invocation base) (p : Parsed base c.cpu s x) : LocalInvocation (squareAt base) := by
  let e := entered .square s
  have call := entered_effect .square base s p.cursor.pc
  have geo := square_geometry p
  have ctx := (LocalState.call (site := .square) p.toLocalState).2
  have src : pairRegion (layout e).input = xArea c.cpu := by rw [geo.arg]; rfl
  have dst : pairRegion (layout e).output = zArea c.cpu := by rw [geo.dest]; rfl
  have child (a : Address) (m : (stack e).Contains a) : (frame c.cpu).Contains a :=
    local_inside c 1008 320 (by decide) (geo.scratch ▸ m)
  have dest (a : Address) (m : (pairRegion (layout e).output).Contains a) : (frame c.cpu).Contains a :=
    local_inside c 1520 96 (by decide) (show (zArea c.cpu).Contains a from dst ▸ m)
  have align : e.spAligned = true := by
    change (e.sp &&& 15#64 == 0#64) = true
    rw [call.stack, p.cursor.stack, working_aligned c]
    rfl
  refine {
    cpu := e
    pc := call.pc
    live := call.live.trans p.cursor.live
    map := fun i => ctx.loaded (.square i)
    codesValid := fun i => c.validCode (.square i)
    inputValid := src.symm ▸ local_valid c 1328 96 (by decide)
    outputValid := dst.symm ▸ local_valid c 1520 96 (by decide)
    stackValid := geo.scratch.symm ▸ local_valid c 1008 320 (by decide)
    poolValid := fun op => c.validLiteral (.square op)
    stackInput := by rw [geo.scratch, src]; exact local_disjoint c 1008 320 1328 96 (by decide) (by decide)
    stackOutput := by rw [geo.scratch, dst]; exact local_disjoint c 1008 320 1520 96 (by decide) (by decide)
    stackCode := fun i a h => c.separated a (.inr (child a h.1)) (.inr (.inl ⟨.square i, h.2⟩))
    outputCode := fun i a h => c.separated a (.inr (dest a h.1)) (.inr (.inl ⟨.square i, h.2⟩))
    stackPool := fun op a h => c.separated a (.inr (child a h.1)) (.inr (.inr ⟨.square op, h.2⟩))
    outputPool := fun op a h => c.separated a (.inr (dest a h.1)) (.inr (.inr ⟨.square op, h.2⟩))
    shares := by
      rw [dst, src]
      exact fun a h => local_disjoint c 1328 96 1520 96 (by decide) (by decide) a ⟨h.2, h.1⟩
    readInput := by
      rw [src]
      exact fun a h => ctx.read a (c.readFrame a (local_inside c 1328 96 (by decide) h))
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
    returnAligned := by rw [call.link]; exact child_return_aligned c .square
    inputAligned := by rw [geo.arg]; exact x_aligned c
    outputAligned := by rw [geo.dest, z_base]; exact stack_address_aligned c _ (by decide) }
  · rw [call.memory, geo.arg]
    exact coeffs_valid p.value p.valid
  · intro op
    have width : 48 ≤ (literalArea base (.square op)).bytes := by
      cases op <;> first | change 48 ≤ 48; decide | change 48 ≤ 56; decide
    exact (ctx.literal_words c (.square op) width).trans (c.constants.squareModulus op)
  · exact (ctx.literal_word c (.square .multiply) 48 (by change 56 ≤ 56; decide)).trans
      (c.constants.mulInverse (.square .multiply) (by simp))
  · change (e.sp - 320#64) &&& 15#64 = 0#64
    exact BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq align) (by decide)

#print axioms squareInvocation

#print axioms square_geometry

end Crypto.BlsG2Uncompress.ARM64
