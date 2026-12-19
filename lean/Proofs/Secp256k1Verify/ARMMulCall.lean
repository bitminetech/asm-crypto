import Proofs.Secp256k1Verify.ARMPointEntry
import Proofs.Secp256k1PointMul.ARMEntryFrame

namespace Crypto.Secp256k1.Verify.ARM64.Multiply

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

structure Context (base sp : BitVec 64) (s : State) : Prop where
  window : NativeWindow s.mem sp 928
  clear : (work sp 928).Disjoint (PointMul.ARM64.constants base)
  table : Readable s.mem (PointMul.ARM64.constants base)
  loaded : ∀ r, (PointMul.ARM64.imageAt base r).CodeLoaded s.mem
  primeWord : (readLimbs s.mem (PointMul.ARM64.constants base).base).value = PointAdd.prime
  inverseWord : (s.mem.read64 ((PointMul.ARM64.constants base).base + 32#64)).toNat = 0xd838091dd2253531
  oneWord : (readLimbs s.mem ((PointMul.ARM64.constants base).base + 40#64)).value = infinity.y.raw.val
  coefficientWord : (readLimbs s.mem ((PointMul.ARM64.constants base).base + 272#64)).value = PointAdd.coefficient.raw.val

theorem invocation {base s t u}
    (prep : PointPrepared .generator s t) (call : Entered (pointSite .generator) base t u)
    (live : s.status = .Running) (env : Context (base + destination .multiply) (s.sp) u) :
    PointMul.ARM64.Invocation (base + destination .multiply) u := by
  have w := env.window.toSpace
  have sp : u.sp = s.sp := call.stack.trans prep.stack
  have ieq : PointMul.ARM64.inputBuffer u = slotAt (s.sp) 96 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved 0 (by decide)).trans prep.first)
  have keq : PointMul.ARM64.scalarBuffer u = slotAt (s.sp) 672 32 :=
    congrArg (fun p => (⟨p,32⟩ : Region)) ((call.saved 1 (by decide)).trans prep.second)
  have oeq : PointMul.ARM64.outputBuffer u = slotAt (s.sp) 192 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved 2 (by decide)).trans (prep.product (by decide)))
  have feq : PointMul.ARM64.callerStack u = substack (s.sp) 0 928 := by
    rw [PointMul.ARM64.callerStack,sp,Space.stack_zero]
  have ofit := w.slot 192 96 (by decide)
  have ffit := w.stack 0 928 (by decide)
  have ip := env.window.permit (w.slot 96 96 (by decide))
  have kp := env.window.permit (w.slot 672 32 (by decide))
  have op := env.window.permit ofit
  have fp := env.window.permit ffit
  have ia := w.slot_align 96 96 (by decide)
  have oa := w.slot_align 192 96 (by decide)
  exact {
    pc := call.target
    live := call.live.trans (prep.live.trans live)
    aligned := by
      unfold State.spAligned
      rw [sp]
      simp only [beq_iff_eq]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and,show (15#64).toNat = 2^4-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
      exact w.aligned
    input := by rw [ieq]; exact ip.1
    scalar := by rw [keq]; exact kp.1
    output := by rw [oeq]; exact op.2
    stackRead := by rw [feq]; exact fp.1
    stackWrite := by rw [feq]; exact fp.2
    table := env.table
    inputAligned := by rw [ieq]; exact ia
    scalarAligned := by rw [keq]; exact w.slot_align 672 32 (by decide)
    outputAligned := by rw [oeq]; exact oa
    separate := by rw [oeq,ieq]; exact w.slots _ _ _ _ (by decide) (by decide) (by decide)
    separateScalar := by rw [oeq,keq]; exact w.slots _ _ _ _ (by decide) (by decide) (by decide)
    stackInput := by rw [feq,ieq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    stackScalar := by rw [feq,keq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    stackOutput := by rw [feq,oeq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    stackTable := by rw [feq]; exact ffit.2.away env.clear
    outputTable := by rw [oeq]; exact ofit.2.away env.clear
    loaded := env.loaded
    primeWord := env.primeWord
    inverseWord := env.inverseWord
    oneWord := env.oneWord
    coefficientWord := env.coefficientWord }

end Crypto.Secp256k1.Verify.ARM64.Multiply

namespace Crypto.Secp256k1.Verify.ARM64.Peer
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
    (prep : PointPrepared .peer s t) (call : Entered (pointSite .peer) base t u)
    (live : s.status = .Running) (env : Multiply.Context (base + destination .multiply) (s.sp) u) :
    PointMul.ARM64.Invocation (base + destination .multiply) u := by
  have w := env.window.toSpace
  have sp : u.sp = s.sp := call.stack.trans prep.stack
  have ieq : PointMul.ARM64.inputBuffer u = slotAt (s.sp) 0 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved 0 (by decide)).trans prep.first)
  have keq : PointMul.ARM64.scalarBuffer u = slotAt (s.sp) 704 32 :=
    congrArg (fun p => (⟨p,32⟩ : Region)) ((call.saved 1 (by decide)).trans prep.second)
  have oeq : PointMul.ARM64.outputBuffer u = slotAt (s.sp) 288 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved 2 (by decide)).trans (prep.product (by decide)))
  have feq : PointMul.ARM64.callerStack u = substack (s.sp) 0 928 := by
    rw [PointMul.ARM64.callerStack,sp,Space.stack_zero]
  have ofit := w.slot 288 96 (by decide)
  have ffit := w.stack 0 928 (by decide)
  have ip := env.window.permit (w.slot 0 96 (by decide))
  have kp := env.window.permit (w.slot 704 32 (by decide))
  have op := env.window.permit ofit
  have fp := env.window.permit ffit
  have ia := w.slot_align 0 96 (by decide)
  have oa := w.slot_align 288 96 (by decide)
  exact {
    pc := call.target
    live := call.live.trans (prep.live.trans live)
    aligned := by
      unfold State.spAligned
      rw [sp]
      simp only [beq_iff_eq]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and,show (15#64).toNat = 2^4-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
      exact w.aligned
    input := by rw [ieq]; exact ip.1
    scalar := by rw [keq]; exact kp.1
    output := by rw [oeq]; exact op.2
    stackRead := by rw [feq]; exact fp.1
    stackWrite := by rw [feq]; exact fp.2
    table := env.table
    inputAligned := by rw [ieq]; exact ia
    scalarAligned := by rw [keq]; exact w.slot_align 704 32 (by decide)
    outputAligned := by rw [oeq]; exact oa
    separate := by rw [oeq,ieq]; exact w.slots _ _ _ _ (by decide) (by decide) (by decide)
    separateScalar := by rw [oeq,keq]; exact w.slots _ _ _ _ (by decide) (by decide) (by decide)
    stackInput := by rw [feq,ieq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    stackScalar := by rw [feq,keq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    stackOutput := by rw [feq,oeq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    stackTable := by rw [feq]; exact ffit.2.away env.clear
    outputTable := by rw [oeq]; exact ofit.2.away env.clear
    loaded := env.loaded
    primeWord := env.primeWord
    inverseWord := env.inverseWord
    oneWord := env.oneWord
    coefficientWord := env.coefficientWord }

end Crypto.Secp256k1.Verify.ARM64.Peer
