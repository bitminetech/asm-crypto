import Proofs.Ed25519PublicKey.X86CallerPointSnapshots
import Proofs.Ed25519PublicKey.X86CallerPointLink

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.X86_64 (byteView)
open Crypto.ARM64.Imported (address_delta)

private theorem stackPoint_at (s : Cpu) (off : Nat) :
    stackPoint s off = pointAt s (s.regs.get .rsp + BitVec.ofNat 64 off) := by
  simp only [stackPoint, pointAt, fieldArgument, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

private theorem sourceDisjoint (s : Cpu) (r : GPR) (dst gap : Nat) (fit : dst + gap + 128 < 2^64)
    (same : s.regs.get r = (s.regs.get .rsp + BitVec.ofNat 64 dst) + BitVec.ofNat 64 gap) :
    SnapshotSourceDisjoint s r dst 16 := by
  intro i j
  rw [same, BitVec.add_assoc (s.regs.get .rsp + BitVec.ofNat 64 dst),
    BitVec.add_assoc (s.regs.get .rsp + BitVec.ofNat 64 dst), address_delta, ← BitVec.ofNat_add,
    ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; have := j.isLt; omega)]
  omega

private theorem leftGap (op : PointOperation) : roundCoreOffset op + (720 - roundCoreOffset op) = 720 := by
  cases op <;> decide

private theorem leftPtrRelative {op s} (snap : CallerPointSnapshots op s) :
    (pointTarget op (roundCallEntry op s)).regs.get .rsi =
      ((pointTarget op (roundCallEntry op s)).regs.get .rsp + 0#64) +
        BitVec.ofNat 64 (720 - roundCoreOffset op) := by
  rw [snap.leftPtr, BitVec.add_zero, snap.targetStack, BitVec.add_assoc, ← BitVec.ofNat_add, leftGap,
    pointRoundStackFloor, show BitVec.ofNat 64 720 = 720#64 from rfl, BitVec.sub_add_cancel]

private theorem rightPtrRelative {s} (snap : CallerPointSnapshots .addition s) :
    (pointLeft .addition (roundCallEntry .addition s)).regs.get .rdx =
      ((pointLeft .addition (roundCallEntry .addition s)).regs.get .rsp + 128#64) + 768#64 := by
  rw [snap.rightPtr rfl, snap.leftStack, snap.targetStack, BitVec.add_assoc, BitVec.add_assoc, pointRoundStackFloor]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem sourceInterior (s : Cpu) (off j : Nat) (fit : off + j < 4096) :
    (s.regs.get .rsp + BitVec.ofNat 64 off + BitVec.ofNat 64 j - pointRoundStackFloor s).toNat =
      720 + off + j := by
  have address : s.regs.get .rsp = pointRoundStackFloor s + 720#64 := by
    rw [pointRoundStackFloor, BitVec.sub_add_cancel]
  conv_lhs => rw [address]
  rw [BitVec.add_assoc, BitVec.add_assoc, address_delta, ← BitVec.ofNat_add,
    ← show BitVec.ofNat 64 720 = 720#64 from rfl, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  omega

set_option maxRecDepth 8192 in
theorem callerSnapshots_leftCopy {op s} (snap : CallerPointSnapshots op s) :
    pointAt (pointLeft op (roundCallEntry op s))
      ((pointLeft op (roundCallEntry op s)).regs.get .rsp) = pointAt s (s.regs.get .rsp) := by
  let ready := pointTarget op (roundCallEntry op s)
  let left := pointLeft op (roundCallEntry op s)
  have copy := snapshotPoint_copies ready .rsi 0 snap.targetLive (by decide)
    (sourceDisjoint ready .rsi 0 (720 - roundCoreOffset op) (by cases op <;> decide) (leftPtrRelative snap))
  have leftValue : pointAt left (ready.regs.get .rsp + BitVec.ofNat 64 0) =
      pointAt ready (ready.regs.get .rsi) := copy
  rw [show left.regs.get .rsp = ready.regs.get .rsp from snap.leftStack]
  rw [show ready.regs.get .rsi = _ from snap.leftPtr, BitVec.add_zero] at leftValue
  rw [leftValue]
  apply pointAt_byteEquality
  intro j fit
  apply snap.keepsSource
  rw [← BitVec.add_zero (s.regs.get .rsp), ← show BitVec.ofNat 64 0 = 0#64 from rfl]
  rw [sourceInterior s 0 j (by omega)]
  omega

set_option maxRecDepth 8192 in
theorem callerSnapshots_rightCopy {s} (snap : CallerPointSnapshots .addition s) :
    stackPoint (pointOperands .addition (roundCallEntry .addition s)) 128 =
      pointAt s (s.regs.get .rsp + 256#64) := by
  let left := pointLeft .addition (roundCallEntry .addition s)
  let both := pointOperands .addition (roundCallEntry .addition s)
  have registers := snapshotWords_keepsRegister left .rdx 128 snap.leftLive .rsp (by decide) 16
  have copied := snapshotPoint_copies left .rdx 128 snap.leftLive (by decide)
    (sourceDisjoint left .rdx 128 768 (by decide) (rightPtrRelative snap))
  have rightValue : pointAt both (left.regs.get .rsp + BitVec.ofNat 64 128) =
      pointAt left (left.regs.get .rdx) := copied
  rw [stackPoint_at, show both.regs.get .rsp = left.regs.get .rsp from registers.1,
    rightValue, show left.regs.get .rdx = _ from snap.rightPtr rfl]
  apply pointAt_byteEquality
  intro j fit
  apply snap.keepsRight
  rw [sourceInterior s 256 j (by omega)]
  omega

set_option maxRecDepth 8192 in
theorem callerSnapshots_leftOperand {op s} (snap : CallerPointSnapshots op s) :
    stackPoint (pointOperands op (roundCallEntry op s)) 0 = pointAt s (s.regs.get .rsp) := by
  have value := callerSnapshots_leftCopy snap
  cases op with
  | doubling => simpa only [stackPoint_at, BitVec.add_zero] using value
  | addition =>
    let left := pointLeft .addition (roundCallEntry .addition s)
    let both := pointOperands .addition (roundCallEntry .addition s)
    have registers := snapshotWords_keepsRegister left .rdx 128 snap.leftLive .rsp (by decide) 16
    rw [stackPoint_at, show both.regs.get .rsp = left.regs.get .rsp from registers.1, BitVec.add_zero, ← value]
    apply pointAt_byteEquality
    intro j fit
    have bytes := snapshotWords_frame left .rdx 128 16 snap.leftLive (left.regs.get .rsp + BitVec.ofNat 64 j)
      (fun i bound => slotGap _ j (128 + 8 * i) (by omega) (by omega) 8 (by decide) (Or.inl (by omega)))
    exact congrArg Prod.snd (Option.some.inj bytes)

end Crypto.Ed25519.PublicKey.X86_64
