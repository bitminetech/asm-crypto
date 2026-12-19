import Proofs.Secp256k1Verify.ARMMulCall
import Proofs.Secp256k1PointMul.ARMEntryFrame

namespace Crypto.Secp256k1.Verify.ARM64.Combine

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_region_write caller_outside_delta)
open Crypto.HMACSHA256 (stackRegion regionSlice stackRegion_slice regionSlice_valid regionSlice_inside
  regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem writeWords_outside decodedEvents)
open Crypto.Poly1305.ARM64 (reserveLocals callerEnter enter_caller run_append checkStraightLine)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.Secp256k1.PointMul.ARM64

set_option maxRecDepth 26000
set_option maxHeartbeats 3500000

open Crypto.Secp256k1.PointMul

theorem invocation {base s t u}
    (prep : PointPrepared .combine s t) (call : Entered (pointSite .combine) base t u)
    (live : s.status = .Running) (env : Multiply.Context (base + destination .multiply) (s.sp) u) :
    PointAdd.ARM64.Invocation (addBase (base + destination .multiply)) u := by
  have w := env.window.toSpace
  have sp : u.sp = s.sp := call.stack.trans prep.stack
  have ieq : PointAdd.ARM64.inputBuffer u = slotAt (s.sp) 192 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved 0 (by decide)).trans prep.first)
  have keq : PointAdd.ARM64.secondBuffer u = slotAt (s.sp) 288 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved 1 (by decide)).trans prep.second)
  have oeq : PointAdd.ARM64.outputBuffer u = slotAt (s.sp) 384 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved 2 (by decide)).trans (prep.product (by decide)))
  have feq : PointAdd.ARM64.stackBuffer u = substack (s.sp) 0 544 := by
    rw [PointAdd.ARM64.stackBuffer,sp,Space.stack_zero]; rfl
  have ofit := w.slot 384 96 (by decide)
  have ffit := w.stack 0 544 (by decide)
  have ip := env.window.permit (w.slot 192 96 (by decide))
  have kp := env.window.permit (w.slot 288 96 (by decide))
  have op := env.window.permit ofit
  have fp := env.window.permit ffit
  have ia := w.slot_align 192 96 (by decide)
  have oa := w.slot_align 384 96 (by decide)
  have aligned : u.spAligned = true := by
      unfold State.spAligned
      rw [sp]
      simp only [beq_iff_eq]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and,show (15#64).toNat = 2^4-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
      exact w.aligned
  have table : PointAdd.ARM64.literals (addBase (base + destination .multiply)) = PointMul.ARM64.constants (base + destination .multiply) := by
    unfold PointAdd.ARM64.literals PointMul.ARM64.constants addBase
    rw [BitVec.add_assoc]; rfl
  exact {
    start := by rw [call.target,addBase,BitVec.add_assoc]; rfl
    live := call.live.trans (prep.live.trans live)
    aligned := aligned
    saveAligned := aligned_saves aligned
    input := by rw [ieq]; exact ip.1
    second := by rw [keq]; exact kp.1
    output := by rw [oeq]; exact op.2
    stackRead := by rw [feq]; exact fp.1
    stackWrite := by rw [feq]; exact fp.2
    inputAligned := by rw [ieq]; exact ia
    secondAligned := by rw [keq]; exact w.slot_align 288 96 (by decide)
    outputAligned := by rw [oeq]; exact oa
    separate := by rw [oeq,ieq]; exact w.slots _ _ _ _ (by decide) (by decide) (by decide)
    separateSecond := by rw [oeq,keq]; exact w.slots _ _ _ _ (by decide) (by decide) (by decide)
    stackInput := by rw [feq,ieq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    stackSecond := by rw [feq,keq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    stackOutput := by rw [feq,oeq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    stackTable := by rw [feq,table]; exact ffit.2.away env.clear
    outputTable := by rw [oeq,table]; exact ofit.2.away env.clear
    primeWord := by rw [table]; exact env.primeWord
    inverseWord := by rw [table]; exact env.inverseWord
    coefficientWord := by rw [table]; exact env.coefficientWord
    table := by rw [table]; exact env.table
    loaded := fun i => env.loaded (.add i) }

end Crypto.Secp256k1.Verify.ARM64.Combine
