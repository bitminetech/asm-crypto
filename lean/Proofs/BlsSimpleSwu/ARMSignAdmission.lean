import Proofs.BlsSimpleSwu.ARMSignGeometry
import Proofs.BlsFp2Sgn0.ARMEqual

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.BlsFp2Sgn0.ARM64 (AmbientInvocation inputRegion outputRegion stackRegion)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.BlsFp2Sgn0.ARM64 renaming coefficient → signCoefficient

variable {base : Address} {s : State} {y : Bool}

theorem sign_coefficients (e : State) :
    (signCoefficient e false).base = (inputRegion e).base ∧
      (signCoefficient e true).base = (inputRegion e).base + 48#64 := by
  simp [signCoefficient,regionSlice]

def signInvocation (c : Invocation base) (p : SignReady base c.cpu s y) :
    AmbientInvocation (signAt base) := by
  let e := entered (signSite y) s
  have call := entered_effect (signSite y) base s p.cursor.pc
  have geo := sign_geometry p
  have ctx := (LocalState.call (site := signSite y) p.toLocalState).2
  have child (a : Address) (m : (stackRegion e).Contains a) : (frame c.cpu).Contains a := by
    rw [geo.child] at m
    exact local_inside c 1136 320 (by decide) m
  have bit (a : Address) (m : (outputRegion e).Contains a) : (frame c.cpu).Contains a := by
    rw [geo.dst] at m
    exact local_inside c _ _ ((sign_bound y).trans (by decide)) m
  refine {
    cpu := e
    pc := by rw [call.pc]; cases y <;> rfl
    live := call.live.trans p.cursor.live
    wrapperLoaded := ctx.loaded (.sign .wrapper)
    canonicalLoaded := ctx.loaded (.sign (.canonical .canonical))
    multiplyLoaded := ctx.loaded (.sign (.canonical .multiply))
    returnAligned := by rw [call.link]; exact child_return_aligned c (signSite y)
    stackAligned := by
      change (e.sp &&& 15#64 == 0#64) = true
      rw [call.stack,p.cursor.stack,working_aligned c]; rfl
    inputAligned := by rw [geo.src]; exact operand_aligned c (signSource y)
    outputAligned := by
      rw [geo.dst,signArea,scratch_base]
      exact stack_address_aligned c _ (by cases y <;> decide)
    poolAligned := c.alignedLiteral .signModulus
    wrapperValid := c.validCode (.sign .wrapper)
    canonicalValid := c.validCode (.sign (.canonical .canonical))
    multiplyValid := c.validCode (.sign (.canonical .multiply))
    poolValid := c.validLiteral .signModulus
    stackValid := by rw [geo.child]; exact local_valid c 1136 320 (by decide)
    inputValid := by rw [geo.src]; exact Operand.valid (layout_valid c) (signSource y)
    outputValid := by rw [geo.dst]; exact sign_valid c y
    separated := sign_separated c p
    stackOutput := by
      rw [geo.child,geo.dst]
      exact local_disjoint c 1136 320 (1456 + signOffset y) 8 (by omega) ((sign_bound y).trans (by decide))
    readInput := by rw [geo.src]; exact operand_read c ctx (signSource y)
    readPool := fun a h => ctx.read a (c.readLiteral .signModulus a h)
    readStack := fun a h => ctx.read a (c.readFrame a (child a h))
    writeStack := fun a h => ctx.write a (c.writeFrame a (child a h))
    writeOutput := fun a h => ctx.write a (c.writeFrame a (bit a h))
    lowCanonical := by rw [(sign_coefficients e).1,geo.src,call.memory]; exact p.canonical.1
    highCanonical := by rw [(sign_coefficients e).2,geo.src,call.memory]; exact p.canonical.2
    modulusMatch := (ctx.literal_words c .signModulus (by change 48 ≤ 56; decide)).trans
      (c.constants.directModulus .signModulus (by simp))
    inverseMatch := (ctx.literal_word c .signModulus 48 (by change 56 ≤ 56; decide)).trans
      (c.constants.mulInverse .signModulus (by simp)) }

#print axioms signInvocation

#print axioms sign_coefficients

end Crypto.BlsSimpleSwu.ARM64
