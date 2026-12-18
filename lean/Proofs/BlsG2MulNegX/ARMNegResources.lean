import Proofs.BlsG2MulNegX.ARMMulResources
import Proofs.BlsG2MulNegX.Memory
import Proofs.BlsG2Neg.ARM64Equal

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

namespace Crypto.BlsG2MulNegX.ARM64
open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsG2Neg.ARM64 (AmbientInvocation inputAddress outputAddress frameRegion)
open Crypto.BlsG2Mul (Holds)
open EthLib.Cryptography.Bls (G2)

def inputPoint (s : State) := decode (readPoint s.mem (point s))

variable {base : Word} {c : Invocation base} {s u : State}

structure NegReady (c : Invocation base) (s : State) : Prop where
  stable : Stable c s
  pc : s.pc = negBase base
  link : s.readReg64 .lr = base+60#64
  stack : s.sp = c.cpu.sp-96#64
  live : s.status = .Running
  src : inputAddress s = pos c.cpu
  dst : outputAddress s = neg c.cpu
  point : Holds s.mem (pos c.cpu) (positive (inputPoint c.cpu))

namespace NegReady

theorem window (h : NegReady c s) : frameRegion s = slice (stackRegion c.cpu) 2624 96 := by
  change Region.mk (s.sp-96#64) 96 = Region.mk (c.cpu.sp-2816#64+2624#64) 96
  rw [h.stack]
  congr 1
  bv_omega

theorem inside (h : NegReady c s) (p : Word) (hit : (frameRegion s).Contains p) :
    (stackRegion c.cpu).Contains p := by
  rw [h.window] at hit
  exact slice_inside _ 2624 96 (c.destValid .stack) (by change _ ≤ 2816; decide) (by decide) p hit

theorem away (h : NegReady c s) : (frameRegion s).Disjoint (frame c.cpu) := by
  rw [h.window,c.frame_eq]
  exact slices_disjoint _ 2624 96 2720 96 (c.destValid .stack) (by decide) (by change _ ≤ 2816; decide)
    (by decide) (by decide)

def resources (h : NegReady c s) : AmbientInvocation (negBase base) := by
  have a := h.stable
  refine {
    cpu := s
    pc := h.pc
    live := h.live
    wrapperImage := a.code (.neg .wrapper)
    fpImage := a.code (.neg .callee)
    inputValid := by rw [h.src]; exact c.destValid .pos
    outputValid := by rw [h.dst]; exact c.destValid .neg
    frameValid := by
      rw [h.window]
      exact slice_valid _ _ _ (c.destValid .stack) (by change _ ≤ 2816; decide) (by decide)
    wrapperValid := c.codeValid (.neg .wrapper)
    fpValid := c.codeValid (.neg .callee)
    modulusValid := c.sourceValid .negModulus
    stackAligned := by
      change ((s.sp &&& 15#64) == 0#64) = true
      rw [h.stack,c.frame_aligned]; rfl
    frameAligned := by
      rw [h.stack]
      exact BlsG2Add.ARM64.aligned_sub _ _ c.frame_aligned (by decide)
    returnAligned := by
      rw [h.link,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),Nat.add_mod,
        Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 4 ∣ 8) (Nat.dvd_of_mod_eq_zero c.alignedBase))]
      decide
    inputAligned := by rw [h.src]; exact c.alignedPos
    outputAligned := by rw [h.dst]; exact c.alignedNeg
    inputPoint := by rw [h.src]; exact neg_input h.point
    pointsDisjoint := by rw [h.src,h.dst]; exact c.disjoint .pos .neg (by decide)
    frameInput := by rw [h.src]; exact fun p hit => c.disjoint .stack .pos (by decide) p ⟨h.inside p hit.1,hit.2⟩
    frameOutput := by rw [h.dst]; exact fun p hit => c.disjoint .stack .neg (by decide) p ⟨h.inside p hit.1,hit.2⟩
    frameWrapper := fun p hit => c.separate .stack (.neg .wrapper) p ⟨h.inside p hit.1,hit.2⟩
    frameFp := fun p hit => c.separate .stack (.neg .callee) p ⟨h.inside p hit.1,hit.2⟩
    frameModulus := fun p hit => c.immutable .stack .negModulus p ⟨h.inside p hit.1,hit.2⟩
    outputWrapper := by rw [h.dst]; exact c.separate .neg (.neg .wrapper)
    outputFp := by rw [h.dst]; exact c.separate .neg (.neg .callee)
    outputModulus := by rw [h.dst]; exact c.immutable .neg .negModulus
    readInput := by rw [h.src]; exact fun p hit => a.readable p _ (c.readDest .pos p hit)
    writeOutput := by rw [h.dst]; exact fun p hit => a.context.writable p _ (c.writes .neg p hit)
    readFrame := fun p hit => a.readable p _ (c.readDest .stack p (h.inside p hit))
    writeFrame := fun p hit => a.context.writable p _ (c.writes .stack p (h.inside p hit))
    readModulus := fun p hit => a.readable p _ (c.reads .negModulus p hit)
    modulus := (a.constant .negModulus (by change 48 ≤ 48; decide)).trans c.negModulus
  }
end NegReady

end Crypto.BlsG2MulNegX.ARM64
