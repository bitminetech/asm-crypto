import Proofs.Ed25519PublicKey.RISCV64CallerPowerFrame

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64

structure EncoderOperands (s : CPU) : Prop where
  powerSP : (encodePowerEntry s).reg 2#5 = reservedStack s 96
  powerOutput : (encodePowerEntry s).reg 10#5 = reservedStack s 96
  powerInput : (encodePowerEntry s).reg 11#5 = s.reg 11#5 + 64#64
  exponent : (encodePowerEntry s).reg 12#5 = s.pc + 2200#64
  xSP : (encodeXEntry s).reg 2#5 = reservedStack s 96
  xOutput : (encodeXEntry s).reg 10#5 = reservedStack s 96 + 32#64
  xInput : (encodeXEntry s).reg 11#5 = s.reg 11#5
  xReciprocal : (encodeXEntry s).reg 12#5 = reservedStack s 96
  ySP : (encodeYEntry s).reg 2#5 = reservedStack s 96
  yOutput : (encodeYEntry s).reg 10#5 = reservedStack s 96 + 64#64
  yInput : (encodeYEntry s).reg 11#5 = s.reg 11#5 + 32#64
  yReciprocal : (encodeYEntry s).reg 12#5 = reservedStack s 96
  xFreezeInput : (encodeFreezeXEntry s).reg 11#5 = reservedStack s 96 + 32#64
  xFreezeOutput : (encodeFreezeXEntry s).reg 10#5 = reservedStack s 96 + 32#64
  yFreezeInput : (encodeFreezeYEntry s).reg 11#5 = reservedStack s 96 + 64#64
  yFreezeOutput : (encodeFreezeYEntry s).reg 10#5 = reservedStack s 96 + 64#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem encoderOperands_fromFlow (s : CPU) (flow : EncoderBodyFlow s) : EncoderOperands s := by
  have t := encodeCall_args .power (encodeSaved s)
  have x := encodeCall_args .xProduct (encodeReciprocal s)
  have y := encodeCall_args .yProduct (encodeRawX s)
  have xf := encodeCall_args .xFreeze (encodeRawY s)
  have yf := encodeCall_args .yFreeze (encodeCanonicalX s)
  have initial := encoderPointers s
  refine ⟨encodePowerEntry_stack s |>.trans (encodeSaved_stack s), ?_, ?_, ?_,
    x.stack.trans flow.afterPower.stack, ?_, x.left.trans flow.afterPower.pointee, x.right.trans flow.afterPower.stack,
    y.stack.trans flow.afterX.stack, ?_, ?_, y.right.trans flow.afterX.stack, ?_, ?_, ?_, ?_⟩
  · have q : (encodePowerEntry s).reg 10#5 = (encodeSaved s).reg 2#5 + 0#64 := t.destination
    rw [q, BitVec.add_zero, encodeSaved_stack]
  · exact t.left.trans (congrArg (· + 64#64) initial.2)
  · have q : (encodePowerEntry s).reg 12#5 = (encodeSaved s).pc + 2168#64 := t.right
    rw [q, savedCursor, BitVec.add_assoc]
    rfl
  · exact x.destination.trans (congrArg (· + 32#64) flow.afterPower.stack)
  · exact y.destination.trans (congrArg (· + 64#64) flow.afterX.stack)
  · exact y.left.trans (congrArg (· + 32#64) flow.afterX.pointee)
  · exact xf.left.trans (congrArg (· + 32#64) flow.afterY.stack)
  · exact xf.destination.trans (congrArg (· + 32#64) flow.afterY.stack)
  · exact yf.left.trans (congrArg (· + 64#64) flow.afterFreezeX.stack)
  · exact yf.destination.trans (congrArg (· + 64#64) flow.afterFreezeX.stack)

private theorem stackFar (sp : Addr) (i : Fin 32) :
    104 ≤ (sp + 336#64 + BitVec.ofNat 64 i.val - (sp - 112#64)).toNat := by
  have pos : sp + 336#64 + BitVec.ofNat 64 i.val =
      (sp - 112#64) + (448#64 + BitVec.ofNat 64 i.val) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [← BitVec.add_assoc (-112#64)]
    rfl
  rw [pos, Crypto.ARM64.Imported.address_delta]
  exact (show ∀ j : Fin 32, 104 ≤ (448#64 + BitVec.ofNat 64 j.val).toNat by decide +kernel) i

set_option maxRecDepth 8192 in
theorem encoderPowerGeometry (s : CPU) (flow : EncoderBodyFlow s) (args : EncoderOperands s)
    (point : s.reg 11#5 = s.reg 2#5 + 64#64) : PowerInputCopyGeometry (encodePowerEntry s) := by
  let t := encodePowerEntry s
  refine ⟨?_, ?_⟩
  · intro i
    have source : t.reg 11#5 = reservedStack s 96 + 336#64 := by
      rw [show t.reg 11#5 = _ from args.powerInput, point, reservedStack]
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [source, savedBase, show t.reg 2#5 = _ from args.powerSP]
    exact stackFar _ i
  · intro i j
    have current : reservedStack t 64 = reservedStack s 96 - 176#64 := by
      rw [reservedStack, show t.reg 2#5 = _ from args.powerSP]
    rw [powerSnapshot_source, snapshotBase, snapshot_start_stack, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero, show t.reg 11#5 = _ from args.powerInput, current,
      BitVec.add_assoc (s.reg 11#5 + 64#64), ← BitVec.ofNat_add]
    exact flow.afterPower.memory.powerInputGap ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

end Crypto.Ed25519.PublicKey.RISCV64
