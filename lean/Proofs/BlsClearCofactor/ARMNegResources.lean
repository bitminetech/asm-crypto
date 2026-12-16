import Proofs.BlsClearCofactor.ARMGrants
import Proofs.BlsG2Neg.ARM64Equal

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsClearCofactor.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsClearCofactorImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsG2Mul (Holds Canonical)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

open Crypto.BlsG2Neg.ARM64 (inputAddress outputAddress AmbientInvocation fpModulus)
variable {base : Word} {c : Invocation base} {s : State} {a d : Slot}
  {q : EthLib.Cryptography.Bls.G2}

def negResources (h : Nested c s .neg) (x : inputAddress s = loc c.cpu a)
    (y : outputAddress s = loc c.cpu d) (ne : a ≠ d) (dst : d ≠ .input)
    (src : Holds s.mem (loc c.cpu a) q) : AmbientInvocation (target base .neg) := by
  have pool (p : Word) (hit : (fpModulus (target base .neg)).Contains p) :
      constants base p := .inr (.inr (.inr (.inl hit)))
  have shared (p : Word) (hit : (fpModulus (target base .neg)).Contains p) :
      (scopeAt base c.cpu).shared p := .inr (.inl (pool p hit))
  exact {
    cpu := s
    pc := h.pc
    live := h.live
    wrapperImage := h.code (.neg .wrapper)
    fpImage := h.code (.neg .callee)
    inputValid := by rw [x];exact c.layout.valid a
    outputValid := by rw [y];exact c.layout.valid d
    frameValid := h.valid
    wrapperValid := c.codeValid (.neg .wrapper)
    fpValid := c.codeValid (.neg .callee)
    modulusValid := h.tables.negValid
    stackAligned := h.aligned
    frameAligned := by
      rw [h.sp]
      exact BlsG2Add.ARM64.aligned_sub _ _ c.frame_aligned (by decide)
    returnAligned := h.link
    inputAligned := by rw [x];exact c.layout.aligned a
    outputAligned := by rw [y];exact c.layout.aligned d
    inputPoint := by rw [x];exact BlsG2MulNegX.neg_input src
    pointsDisjoint := by rw [x,y];exact c.layout.apart a d ne
    frameInput := by rw [x];exact h.apart a
    frameOutput := by rw [y];exact h.apart d
    frameWrapper := h.publicStack (fun _ hit => .inl ⟨.neg .wrapper,hit⟩)
    frameFp := h.publicStack (fun _ hit => .inl ⟨.neg .callee,hit⟩)
    frameModulus := h.publicStack shared
    outputWrapper := by rw [y];exact h.publicSlot dst (fun _ hit => .inl ⟨.neg .wrapper,hit⟩)
    outputFp := by rw [y];exact h.publicSlot dst (fun _ hit => .inl ⟨.neg .callee,hit⟩)
    outputModulus := by rw [y];exact h.publicSlot dst shared
    readInput := by rw [x];exact h.readSlot a
    writeOutput := by rw [y];exact h.writeSlot dst
    readFrame := h.readStack
    writeFrame := h.writeStack
    readModulus := fun p hit => h.readPool p (pool p hit)
    modulus := h.tables.neg
  }

end Crypto.BlsClearCofactor.ARM64
