import Proofs.SHA512Blocks.ARM64OrdinaryBlockGeometry
import Proofs.SHA512Blocks.ARM64OrdinaryUpdateFront

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.HMACSHA256.ARM64 (enter_code enteredState)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)

structure OrdinaryBlockSite (base : Word) (call : Invocation base) : Prop where
  reached : LinkedPath call.view (updateGate (updateEntry call.view))
  aligned : (updateGate (updateEntry call.view)).spAligned = true
  stack : (updateGate (updateEntry call.view)).sp = call.view.sp - 416#64
  addresses : fullAddresses (updateGate (updateEntry call.view)) = rootBlockAddresses call
  count : (updateGate (updateEntry call.view)).readReg64 .x2 = rootBlockCount call

set_option maxRecDepth 8192 in
theorem ordinaryBlockSite {base : Word} (call : Invocation base) : OrdinaryBlockSite base call := by
  let s := call.view
  let up := updateEntry s
  let t := updateGate up
  let length := BitVec.ofNat 64 call.message.bytes.size
  have upStage := ordinaryUpdateStage call
  have front := ordinaryUpdateFront call
  obtain ⟨prelude, _, _, _⟩ := updatePrelude_replays up front.grants upStage.pc upStage.text upStage.running
  have path : LinkedPath up t := by
    obtain ⟨_, _, p, forms⟩ := prelude
    exact LinkedPath.from p (linkLocal forms)
  have entered : updatePushed up = enteredState up 112#64 :=
    enter_code up _ front.grants.aligned front.grants.bottom front.grants.save
  have effect := Crypto.SHA512OneShot.ARM64.updateFront_effect_at (updatePushed up) length front.grants.front 88#64
  have gate := Crypto.SHA512OneShot.ARM64.updateBlockGate_effect_at (updateFront up) 28#64
  have stack : t.sp = s.sp - 416#64 := by
    have saved : (updatePushed up).sp = up.sp - 112#64 := congrArg Arm64.State.sp entered
    rw [show t.sp = _ from gate.stack, show (updateFront up).sp = _ from effect.stack, saved,
      show up.sp = _ from upStage.stack, BitVec.sub_sub]
    rfl
  have aligned : t.spAligned = true := by
    change (t.sp &&& 15#64 == 0#64) = true
    rw [stack]
    exact beq_iff_eq.mpr (subAligned s.sp 416 (Nat.le_trans (by decide : 416 ≤ 1056) call.caller.stackSpace) (by decide)
      (beq_iff_eq.mp call.caller.stackAligned))
  have data : t.readReg64 .x20 = s.readReg64 .x0 + BitVec.ofNat 64 call.message.offset := by
    rw [show t.readReg64 .x20 = _ from gate.source, show (updateFront up).readReg64 .x20 = _ from effect.source,
      front.descriptor, front.encoded.offset]
  have hash : t.readReg64 .x19 = s.sp - 304#64 := gate.context.trans (effect.context.trans front.context)
  have count : t.readReg64 .x2 = rootBlockCount call := by
    have fit := call.caller.memory.countFits
    have shift : length >>> 7 = rootBlockCount call := by
      apply BitVec.eq_of_toNat_eq
      unfold length rootBlockCount
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit,
        Nat.shiftRight_eq_div_pow]
      change call.message.bytes.size / 128 = (call.message.bytes.size / 128) % 2^64
      rw [Nat.mod_eq_of_lt (by omega : call.message.bytes.size / 128 < 2^64)]
    exact gate.count.trans ((congrArg (fun x : Word => x >>> (7 : Nat)) effect.count).trans shift)
  refine ⟨upStage.path.trans path, aligned, stack, ?_, count⟩
  unfold fullAddresses rootBlockAddresses
  rw [hash, data, stack, frameAddress s 304 (by decide)]
  have addr : s.sp - 416#64 + 96#64 = call.memory.frame.base + 736#64 := by
    change s.sp - 416#64 + 96#64 = s.sp - 1056#64 + 736#64
    bv_omega
  rw [addr]
  rfl

end Crypto.SHA512Blocks.ARM64.Caller
