import Proofs.Ed25519PublicKey.X86CallerPointMul

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority callerStack)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.X25519.Mul.X86_64 (SpanOutside)

def rootPointStackFloor (s : Cpu) : Val := s.regs.get .rsp - 1416#64

structure PublicPointMemory (windows : Bool) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  images : CallerRoundImages windows base auth s
  readable : FieldReadBytes auth (rootPointStackFloor s) 1416
  writable : FieldWriteBytes auth (rootPointStackFloor s) 1416
  basePoint : FieldReadBytes auth (base + 7352#64) 128
  coefficient : FieldReadBytes auth (base + 7120#64) 32
  coefficientScratch : SpanOutside (base + 7120#64) (rootPointStackFloor s)
  coefficientLink : ∀ j : Fin 32,
    8 ≤ (base + 7120#64 + BitVec.ofNat 64 j.val - (rootPointStackFloor s + 72#64)).toNat

private theorem rootPointRead {windows base auth s} (mem : PublicPointMemory windows base auth s)
    (off len : Nat) (fit : off + len ≤ 1416) :
    FieldReadBytes auth (rootPointStackFloor s + BitVec.ofNat 64 off) len := by
  intro j jFit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact mem.readable (off + j) (by omega)

private theorem rootPointWrite {windows base auth s} (mem : PublicPointMemory windows base auth s)
    (off len : Nat) (fit : off + len ≤ 1416) :
    FieldWriteBytes auth (rootPointStackFloor s + BitVec.ofNat 64 off) len := by
  intro j jFit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact mem.writable (off + j) (by omega)

private theorem rootPointOffset (windows : Bool) (base : Val) :
    imageBase windows base .pointMul = base + 2624#64 := by cases windows <;> rfl

private theorem rootPointAddCoefficient (windows : Bool) (base : Val) :
    imageBase windows base .pointMul + roundTargetOffset .addition + 3856#64 =
      base + 7120#64 := by
  rw [rootPointOffset, BitVec.add_assoc, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
private theorem publicPoint_fromLinkedState {windows base auth s called} (mem : PublicPointMemory windows base auth s)
    (top : PublicKeyEntryMemory base auth s) (path : LinkedPath windows base auth s called)
    (atPC : called.rip = base + 2624#64) (active : called.ms = none)
    (atStack : called.regs.get .rsp = s.regs.get .rsp - 256#64)
    (atScalar : called.regs.get .rsi = s.regs.get .rsp - 248#64)
    (atOutput : called.regs.get .rdi = s.regs.get .rsp - 184#64)
    (readBase : called.regs.get .rdx = base + 7352#64)
    (ret : called.mem.readSize .q (called.regs.get .rsp) = base + 53#64) :
    PointMulCallerMemory windows base auth called := by
  let cursor := mulEntered called
  have images := mem.images.follow path
  have stack : callerStack called 392#64 = rootPointStackFloor s + 720#64 := by
    rw [callerStack, show called.regs.get .rsp = _ from atStack, rootPointStackFloor]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have entry : PointMulEntryMemory (imageBase windows base .pointMul) auth called :=
    ⟨images.pointText, images.pointCode, (rootPointOffset windows base).symm ▸ atPC,
      active, stack.symm ▸ rootPointWrite mem 720 440 (by decide), readBase.symm ▸ mem.basePoint⟩
  let entered := pointMulEntry_fromMemory entry
  have floor : pointRoundStackFloor cursor = rootPointStackFloor s := by
    rw [pointRoundStackFloor, show cursor.regs.get .rsp = _ from entered.stack, stack, BitVec.add_sub_cancel]
  have windowsAtStart : PointRoundStack auth cursor := by
    refine ⟨?_, ?_⟩
    · rw [floor]
      simpa only [BitVec.add_zero] using rootPointRead mem 0 1104 (by decide)
    · rw [floor]
      simpa only [BitVec.add_zero] using rootPointWrite mem 0 976 (by decide)
  have coefficient : PointRoundCoefficient .addition (imageBase windows base .pointMul) auth cursor := by
    have lit := rootPointAddCoefficient windows base
    refine ⟨?_, ?_, ?_⟩
    · intro _; rw [lit]; exact mem.coefficient
    · intro _; rw [lit, floor]; exact mem.coefficientScratch
    · intro _ j; rw [lit, floor]; exact mem.coefficientLink j
  have scalar : called.regs.get .rsi = rootPointStackFloor s + BitVec.ofNat 64 1168 := by
    rw [show called.regs.get .rsi = _ from atScalar, rootPointStackFloor, BitVec.sub_eq_add_neg,
      BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have out : called.regs.get .rdi = rootPointStackFloor s + BitVec.ofNat 64 1232 := by
    rw [show called.regs.get .rdi = _ from atOutput, rootPointStackFloor, BitVec.sub_eq_add_neg,
      BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have target : called.regs.get .rdi = called.regs.get .rsp + 72#64 := by
    rw [show called.regs.get .rdi = _ from atOutput, show called.regs.get .rsp = _ from atStack,
      BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have saves : savedBase called = rootPointStackFloor s + BitVec.ofNat 64 1112 := by
    rw [savedBase, show called.regs.get .rsp = _ from atStack, rootPointStackFloor]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have link : canonical (called.mem.readSize .q (called.regs.get .rsp)) = true := by
    rw [show called.mem.readSize .q (called.regs.get .rsp) = _ from ret]
    exact (top.code.code 53 (by decide +kernel)).1
  exact ⟨entry, images, windowsAtStart, coefficient, scalar.symm ▸ rootPointRead mem 1168 32 (by decide),
    out.symm ▸ rootPointWrite mem 1232 128 (by decide), target, saves.symm ▸ rootPointRead mem 1112 56 (by decide), link⟩

set_option maxRecDepth 8192 in
theorem publicPoint_fromMemory {windows base auth s} (mem : PublicPointMemory windows base auth s)
    (top : PublicKeyEntryMemory base auth s) (dispatch : CallerPointDispatch windows base auth s) :
    PointMulCallerMemory windows base auth (publicMultiplyEntry windows s) :=
  publicPoint_fromLinkedState mem top dispatch.path dispatch.pc dispatch.live dispatch.stack
    dispatch.scalar dispatch.output dispatch.table dispatch.returnPC

end Crypto.Ed25519.PublicKey.X86_64
