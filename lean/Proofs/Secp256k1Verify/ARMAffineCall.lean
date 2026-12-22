import Proofs.Secp256k1Verify.ARMPointEntry
import Proofs.Secp256k1PointAffine.ARMInvocation

namespace Crypto.Secp256k1.Verify.ARM64.Affine

open Arm64 (State Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_read caller_region_write InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.Secp256k1.ModPow.ARM64 (readable_block writable_block)
open Crypto.Secp256k1.PointAffine.ARM64

set_option maxRecDepth 26000
set_option maxHeartbeats 3500000

open Crypto.Secp256k1.PointAffine

structure Context (base sp : BitVec 64) (s : State) : Prop where
  window : NativeWindow s.mem sp 928
  clear : (work sp 928).Disjoint (PointAffine.ARM64.modulusTable base)
  clearExp : (work sp 928).Disjoint (PointAffine.ARM64.exponentTable base)
  clearPowerCode : (work sp 928).Disjoint (Crypto.Secp256k1.ModPow.ARM64.wrapperCode (PointAffine.ARM64.powerBase base))
  clearMultiplyCode : (work sp 928).Disjoint (Crypto.Secp256k1.ModPow.ARM64.multiplierCode (PointAffine.ARM64.powerBase base))
  constantsAlignment : (PointAffine.ARM64.modulusTable base).base.toNat % 8 = 0
  exponentAlignment : (PointAffine.ARM64.exponentTable base).base.toNat % 8 = 0
  table : Readable s.mem (PointAffine.ARM64.modulusTable base)
  exponent : Readable s.mem (PointAffine.ARM64.exponentTable base)
  powerCodeValid : (Crypto.Secp256k1.ModPow.ARM64.wrapperCode (PointAffine.ARM64.powerBase base)).Valid
  multiplyCodeValid : (Crypto.Secp256k1.ModPow.ARM64.multiplierCode (PointAffine.ARM64.powerBase base)).Valid
  loaded : ∀ routine, (PointAffine.ARM64.imageAt base routine).CodeLoaded s.mem
  primeWord : (readLimbs s.mem (PointAffine.ARM64.modulusTable base).base).value = prime
  inverseWord : (s.mem.read64 ((PointAffine.ARM64.modulusTable base).base + 32#64)).toNat = 0xd838091dd2253531
  oneWord : (readLimbs s.mem ((PointAffine.ARM64.modulusTable base).base + 40#64)).value = Crypto.P256.ModPow.encodeMont prime 1
  exponentWord : (readLimbs s.mem (PointAffine.ARM64.exponentTable base).base).value = PointAffine.exponent

theorem invocation {base s t u}
    (prep : PointPrepared .normalize s t) (call : Entered (pointSite .normalize) base t u)
    (live : s.status = .Running) (link : base.toNat % 4 = 0)
    (env : Context (base + destination .affine) (s.sp) u)
    (bounds : ∀ i : Fin 3, (readLimbs u.mem ((slotAt (s.sp) 384 96).base + BitVec.ofNat 64 (32 * i.val))).value < prime) :
    PointAffine.ARM64.Invocation (base + destination .affine) u := by
  have w := env.window.toSpace
  have sp : u.sp = s.sp := call.stack.trans prep.stack
  have ieq : PointAffine.ARM64.inputBuffer u = slotAt (s.sp) 384 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved 0 (by decide)).trans prep.first)
  have oeq : PointAffine.ARM64.outputBuffer u = slotAt (s.sp) 480 64 :=
    congrArg (fun p => (⟨p,64⟩ : Region)) ((call.saved 1 (by decide)).trans prep.second)
  have feq : PointAffine.ARM64.stackBuffer u = substack (s.sp) 0 336 := by
    rw [PointAffine.ARM64.stackBuffer,sp,Space.stack_zero]
  have ofit := w.slot 480 64 (by decide)
  have ffit := w.stack 0 336 (by decide)
  have ip := env.window.permit (w.slot 384 96 (by decide))
  have op := env.window.permit ofit
  have fp := env.window.permit ffit
  have ia := w.slot_align 384 96 (by decide)
  have oa := w.slot_align 480 64 (by decide)
  exact {
    start := call.target
    live := call.live.trans (prep.live.trans live)
    stackAvailable := by rw [sp]; exact Nat.le_trans (by decide : 336 ≤ 928) w.lower
    stackAlignment := by rw [sp]; exact w.aligned
    returnAlignment := by rw [call.link]; change (base + 656#64 + 4#64).toNat % 4 = 0; bv_omega
    inputAlignment := by rw [ieq]; exact ia
    outputAlignment := by rw [oeq]; exact oa
    constantsAlignment := env.constantsAlignment
    exponentAlignment := env.exponentAlignment
    input := by rw [ieq]; exact ip.1
    output := by rw [oeq]; exact op.2
    resultReadable := by rw [oeq]; exact op.1
    stackRead := by rw [feq]; exact fp.1
    stackWrite := by rw [feq]; exact fp.2
    table := env.table
    exponent := env.exponent
    stackInput := by rw [feq,ieq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    stackOutput := by rw [feq,oeq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    stackTable := by rw [feq]; exact ffit.2.away env.clear
    stackExponent := by rw [feq]; exact ffit.2.away env.clearExp
    outputTable := by rw [oeq]; exact ofit.2.away env.clear
    outputExponent := by rw [oeq]; exact ofit.2.away env.clearExp
    separated := by rw [oeq,ieq]; exact w.slots _ _ _ _ (by decide) (by decide) (by decide)
    powerCodeValid := env.powerCodeValid
    multiplyCodeValid := env.multiplyCodeValid
    stackPowerCode := by rw [feq]; exact ffit.2.away env.clearPowerCode
    stackMultiplyCode := by rw [feq]; exact ffit.2.away env.clearMultiplyCode
    loaded := env.loaded
    primeWord := env.primeWord
    inverseWord := env.inverseWord
    oneWord := env.oneWord
    exponentWord := env.exponentWord
    canonical := by rw [ieq]; exact bounds }

end Crypto.Secp256k1.Verify.ARM64.Affine
