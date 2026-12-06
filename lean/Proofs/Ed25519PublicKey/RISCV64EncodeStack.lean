import Proofs.Ed25519PublicKey.RISCV64EncodeReference
import Proofs.Poly1305.RISCV64AeadGatePath

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64

private theorem callerEnter_stack (s : CPU) (bytes : Nat) :
    (execute (callerEnter bytes) s).reg 2#5 = reservedStack s bytes := by
  unfold CPU.reg
  rw [(caller_enter_execution s bytes).1]
  change (s.put 2#5 (reservedStack s bytes)).reg 2#5 = _
  simp

theorem powerEntry_stack (s : CPU) : (powerEntered s).reg 2#5 = reservedStack s 64 := by
  let tail : List Op := [scalar (.add 8 0 12) 2, scalar (.add 18 0 11) 2] ++ snapshotCode 10#5 0 4 ++
    [scalar (.addi 5 0 1#64) 2, scalar (.store .double 5 2 32#64) 2,
      scalar (.store .double 0 2 40#64) 2, scalar (.store .double 0 2 48#64) 2,
      scalar (.store .double 0 2 56#64) 2, scalar (.addi 9 0 254#64) 4]
  have code : powerEntryCode = callerEnter 64 ++ tail := rfl
  rw [powerEntered, code, execute_append]
  exact (execute_keeps_register tail _ 2#5 (by decide +kernel)).trans (callerEnter_stack s 64)

set_option maxRecDepth 8192 in
theorem powerLoop_stack (s : CPU) (n : Nat)
    (rounds : ∀ i < n, PowerRoundGeometry (powerLoop s i)) :
    (powerLoop s n).reg 2#5 = s.reg 2#5 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step := (powerIteration_products (powerLoop s n) (rounds n (by omega))).stack
    exact step.trans (ih (fun j hj => rounds j (by omega)))

attribute [local irreducible] powerLoop powerEntered

set_option maxRecDepth 8192 in
theorem powerReturned_stack (s : CPU) (rounds : ∀ i < 255, PowerRoundGeometry (powerLoop (powerEntered s) i)) :
    (powerReturned s).reg 2#5 = s.reg 2#5 := by
  have computed : (powerComputed s).reg 2#5 = reservedStack s 64 :=
    (powerLoop_stack (powerEntered s) 255 rounds).trans (powerEntry_stack s)
  have copied : (powerCopied s).reg 2#5 = (powerComputed s).reg 2#5 :=
    execute_keeps_register powerOutputCode (powerComputed s) 2#5 (by decide +kernel)
  have restored : (execute powerReturnCode (powerStatusReady (powerCopied s))).reg 2#5 =
      (powerStatusReady (powerCopied s)).reg 2#5 + 176#64 :=
    caller_return_stack 64 (powerStatusReady (powerCopied s))
  have finalized : ((powerStatusReady (powerCopied s)).reg 2#5 + 176#64) = s.reg 2#5 := by
    rw [(powerStatus_frame _).1, copied, computed, reservedStack, BitVec.sub_add_cancel]
  unfold powerReturned
  exact (congrArg (fun t : CPU => t.reg 2#5) (powerReturnWithStatus_serial (powerCopied s))).trans
    (restored.trans finalized)

theorem encodeSaved_stack (s : CPU) :
    (encodeSaved s).reg 2#5 = reservedStack s 96 := by
  unfold encodeSaved encodeEntryCode
  rw [execute_append]
  exact (execute_keeps_register _ _ 2#5 (by decide +kernel)).trans (callerEnter_stack s 96)

theorem encodePowerEntry_stack (s : CPU) :
    (encodePowerEntry s).reg 2#5 = (encodeSaved s).reg 2#5 :=
  execute_keeps_register encodePowerCall (encodeSaved s) 2#5 (by decide +kernel)

private theorem encodeXEntry_stack (s : CPU) :
    (encodeXEntry s).reg 2#5 = (encodeReciprocal s).reg 2#5 :=
  execute_keeps_register encodeXCall (encodeReciprocal s) 2#5 (by decide +kernel)

private theorem encodeYEntry_stack (s : CPU) :
    (encodeYEntry s).reg 2#5 = (encodeRawX s).reg 2#5 :=
  execute_keeps_register encodeYCall (encodeRawX s) 2#5 (by decide +kernel)

theorem encodeFreezeX_stack (s : CPU) :
    (encodeCanonicalX s).reg 2#5 = (encodeRawY s).reg 2#5 := by
  have input : (encodeFreezeXEntry s).reg 2#5 = (encodeRawY s).reg 2#5 :=
    execute_keeps_register encodeFreezeXCall (encodeRawY s) 2#5 (by decide +kernel)
  exact (execute_keeps_register Crypto.Ed25519.Freeze.RISCV64.program (encodeFreezeXEntry s) 2#5
    (by decide +kernel)).trans input

theorem encodeFreezeY_stack (s : CPU) :
    (encodeCanonicalY s).reg 2#5 = (encodeCanonicalX s).reg 2#5 := by
  have input : (encodeFreezeYEntry s).reg 2#5 = (encodeCanonicalX s).reg 2#5 :=
    execute_keeps_register encodeFreezeYCall (encodeCanonicalX s) 2#5 (by decide +kernel)
  exact (execute_keeps_register Crypto.Ed25519.Freeze.RISCV64.program (encodeFreezeYEntry s) 2#5
    (by decide +kernel)).trans input

private theorem encodeFinish_stack (s : CPU) :
    (encodeStored s).reg 2#5 = (encodeCanonicalY s).reg 2#5 :=
  execute_keeps_register encodeFinishCode (encodeCanonicalY s) 2#5 (by decide +kernel)

attribute [local irreducible] encodeSaved encodePowerEntry encodeReciprocal encodeXEntry
  encodeYEntry encodeRawX encodeRawY encodeCanonicalX encodeCanonicalY encodeStored

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem encodeStored_stack (s : CPU) (place : EncodeReferencePlacement s) :
    (encodeStored s).reg 2#5 = reservedStack s 96 := by
  have power : (encodeReciprocal s).reg 2#5 = (encodePowerEntry s).reg 2#5 := by
    unfold encodeReciprocal
    exact powerReturned_stack _ place.power.round
  have x : (encodeRawX s).reg 2#5 = (encodeXEntry s).reg 2#5 := by
    unfold encodeRawX
    exact (field_result .mul _ place.xEven).registers _ (.inl rfl)
  have y : (encodeRawY s).reg 2#5 = (encodeYEntry s).reg 2#5 := by
    unfold encodeRawY
    exact (field_result .mul _ place.yEven).registers _ (.inl rfl)
  calc
    _ = (encodeCanonicalY s).reg 2#5 := encodeFinish_stack s
    _ = (encodeCanonicalX s).reg 2#5 := encodeFreezeY_stack s
    _ = (encodeRawY s).reg 2#5 := encodeFreezeX_stack s
    _ = (encodeYEntry s).reg 2#5 := y
    _ = (encodeRawX s).reg 2#5 := encodeYEntry_stack s
    _ = (encodeXEntry s).reg 2#5 := x
    _ = (encodeReciprocal s).reg 2#5 := encodeXEntry_stack s
    _ = (encodePowerEntry s).reg 2#5 := power
    _ = (encodeSaved s).reg 2#5 := encodePowerEntry_stack s
    _ = _ := encodeSaved_stack s

end Crypto.Ed25519.PublicKey.RISCV64
