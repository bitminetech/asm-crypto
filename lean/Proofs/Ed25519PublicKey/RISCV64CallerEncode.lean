import Proofs.Ed25519PublicKey.RISCV64CallerEncodeProducts

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64

private theorem encoderFinishCursor (s : CPU) : (execute encodeFinishCode s).pc = s.pc + 38#64 := by
  change (s.pc + 2#64 + 2#64 + 2#64 + 4#64 + 2#64 + 4#64 + 2#64 + 4#64 +
    2#64 + 4#64 + 2#64 + 4#64 + 4#64) = _
  simp only [BitVec.add_assoc]
  rfl

structure EncoderBodyFlow (s : CPU) : Prop where
  afterPower : EncoderState s.pc (reservedStack s 96) (s.reg 11#5) (s.reg 10#5) 50 (encodeReciprocal s)
  afterX : EncoderState s.pc (reservedStack s 96) (s.reg 11#5) (s.reg 10#5) 60 (encodeRawX s)
  afterY : EncoderState s.pc (reservedStack s 96) (s.reg 11#5) (s.reg 10#5) 72 (encodeRawY s)
  afterFreezeX : EncoderState s.pc (reservedStack s 96) (s.reg 11#5) (s.reg 10#5) 80 (encodeCanonicalX s)
  afterFreezeY : EncoderState s.pc (reservedStack s 96) (s.reg 11#5) (s.reg 10#5) 88 (encodeCanonicalY s)

def CallerEncodeResult (scope : Crypto.Baseline.BorrowScope) (s : CPU) : Prop :=
  ∃ _ : EncodePlacement s, BorrowedPhase scope.protected s (encodeReturned s) ∧
    (encodeReturned s).reg 2#5 = s.reg 2#5 ∧
    ((encodeXEntry s).reg 1#5).toNat % 2 = 0 ∧ ((encodeYEntry s).reg 1#5).toNat % 2 = 0 ∧
    EncoderBodyFlow s

private theorem encodeSuffix {base sp input output : Addr} {s : CPU}
    (e : EncoderState base sp input output 88 s)
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem) :
    let t := execute encodeFinishCode s
    let out := execute encodeReturnCode t
    SegmentAccess encodeFinishImage encodeFinishCode s t ∧
    SegmentAccess encodeReturnImage encodeReturnCode t out ∧
    BorrowedPhase scope.protected s out ∧ out.reg 2#5 = sp + 208#64 := by
  let t := execute encodeFinishCode s
  have frame : PointByteArea s (s.reg 2#5) 96 := by
    have f := e.memory.frame.slice 0 96 (by decide) (by decide) (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at f
    rw [e.stack]
    exact f
  have out : EncodeDestination s (s.reg 8#5) := e.destination.symm ▸ e.memory.output
  have finish := encodeFinish_fromMemory e.memory.text e.pc e.memory.even frame out
  have done : BorrowedPhase scope.protected s t :=
    borrowedSegmentFromPermissions finish (by decide +kernel) (by decide +kernel) encodeFinish_decode rights
  have stages := e.memory.follow done
  have pc : t.pc = base + 126#64 := by
    rw [show t.pc = _ from encoderFinishCursor s, e.pc, BitVec.add_assoc]
    rfl
  have stack : t.reg 2#5 = sp :=
    (execute_keeps_register encodeFinishCode s 2#5 (by decide +kernel)).trans e.stack
  have saves : PointByteArea t (t.reg 2#5 + 96#64) 104 := by
    rw [stack]
    exact stages.frame.slice 96 104 (by decide) (by decide) (by decide)
  have ret := encodeReturn_fromMemory stages.text pc stages.even saves
  have back := borrowedSegmentFromPermissions ret (by decide +kernel) (by decide +kernel) encodeRet_decode
    (rights.preserved done.permissions)
  have finalSP : (execute encodeReturnCode t).reg 2#5 = sp + 208#64 := by
    unfold encodeReturnCode
    rw [caller_return_stack, stack]
  exact ⟨finish, ret, done.trans back, finalSP⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem callerEncode_fromMemory {s : CPU}
    (mem : EncoderMemory s.pc (reservedStack s 96) (s.reg 11#5) (s.reg 10#5) s)
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem) :
    CallerEncodeResult scope s := by
  obtain ⟨power, save, powerCall, powered, opened⟩ := encoderPower_fromMemory mem rights
  obtain ⟨x, xRun, xReady, xEven⟩ := encoderProduct_fromMemory false opened (rights.preserved powered.permissions)
  have afterX : BorrowedPhase scope.protected s (encodeRawX s) := powered.trans xRun
  obtain ⟨y, yRun, yReady, yEven⟩ := encoderProduct_fromMemory true xReady (rights.preserved afterX.permissions)
  have afterY : BorrowedPhase scope.protected s (encodeRawY s) := afterX.trans yRun
  obtain ⟨fx, fxRun, fxReady⟩ := encoderFreeze_fromCaller false yReady (rights.preserved afterY.permissions)
  have freezeX : BorrowedPhase scope.protected s (encodeCanonicalX s) := afterY.trans fxRun
  obtain ⟨fy, fyRun, fyReady⟩ := encoderFreeze_fromCaller true fxReady (rights.preserved freezeX.permissions)
  have freezeY : BorrowedPhase scope.protected s (encodeCanonicalY s) := freezeX.trans fyRun
  obtain ⟨emit, ret, out, sp⟩ := encodeSuffix fyReady (rights.preserved freezeY.permissions)
  have restored : (encodeReturned s).reg 2#5 = s.reg 2#5 := by
    have same : (encodeReturned s).reg 2#5 = reservedStack s 96 + 208#64 := sp
    rw [same, reservedStack, BitVec.sub_add_cancel]
  let all : EncodePlacement s := ⟨save, powerCall, x.1, y.1, fx.1, fy.1, emit, ret,
    power, x.2, y.2, fx.2, fy.2⟩
  exact ⟨all, freezeY.trans out, restored, xEven, yEven, ⟨opened, xReady, yReady, fxReady, fyReady⟩⟩

end Crypto.Ed25519.PublicKey.RISCV64
