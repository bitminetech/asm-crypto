import Proofs.Ed25519PublicKey.RISCV64CallerEncodeBoundary
import Proofs.Ed25519PublicKey.RISCV64EncodePublicTrace

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

structure EncoderMemory (base sp input output : Addr) (s : CPU) : Prop where
  text : CallerText encodeInstructions base 158 s
  power : CallerText powerInstructions (base + 784#64) 176 s
  mul : CallerText FieldOperation.mul.image (base + 1152#64) 660 s
  freeze : CallerText freezeImage (base + 960#64) 186 s
  even : base.toNat % 2 = 0
  frame : PointByteArea s sp 208
  powerFrame : PointByteArea s (sp - 176#64) 176
  powerScratch : PointByteArea s (sp - 176#64 - 64#64) 64
  mulScratch : PointByteArea s (sp - 64#64) 64
  point : PointByteArea s input 128
  output : EncodeDestination s output
  exponent : ∀ j : Fin 4, ExponentWordMemory s (base + 2200#64 + BitVec.ofNat 64 (8 * j.val))
  powerInputGap : ∀ j : Fin 32, 32 ≤ (input + 64#64 + BitVec.ofNat 64 j.val - (sp - 176#64)).toNat

theorem EncoderMemory.follow {base sp input output : Addr} {s t : CPU} {P}
    (m : EncoderMemory base sp input output s) (run : BorrowedPhase P s t) :
    EncoderMemory base sp input output t := by
  have wr := m.output.follow run
  obtain ⟨_, path⟩ := run
  exact ⟨m.text.native path, m.power.native path, m.mul.native path, m.freeze.native path, m.even,
    m.frame.copy path.permissions path.keepsRead, m.powerFrame.copy path.permissions path.keepsRead,
    m.powerScratch.copy path.permissions path.keepsRead, m.mulScratch.copy path.permissions path.keepsRead,
    m.point.copy path.permissions path.keepsRead, wr, fun j =>
      ⟨(m.exponent j).ram, (m.exponent j).aligned, path.keepsRead _ _ (m.exponent j).read⟩,
    m.powerInputGap⟩

structure EncoderState (base sp input output : Addr) (off : Nat) (s : CPU) : Prop where
  memory : EncoderMemory base sp input output s
  pc : s.pc = base + BitVec.ofNat 64 off
  stack : s.reg 2#5 = sp
  pointee : s.reg 9#5 = input
  destination : s.reg 8#5 = output

theorem encoderPointers (s : CPU) :
    (encodeSaved s).reg 8#5 = s.reg 10#5 ∧ (encodeSaved s).reg 9#5 = s.reg 11#5 := by
  let saved := execute (callerEnter 96) s
  have origin (r : Crypto.RISCV64.Reg) (safe : r ≠ 2#5) : saved.reg r = s.reg r :=
    execute_keeps_register (callerEnter 96) s r (by
      have h : ((callerEnter 96).map Op.target).all (fun target => decide (target = none ∨ target = some 2#5)) = true := by
        decide +kernel
      apply List.all_eq_true.mpr
      intro op present
      have included := of_decide_eq_true (List.all_eq_true.mp h (op.target) (List.mem_map.mpr ⟨op, present, rfl⟩))
      rcases included with none | stack
      · simp [none]
      · simp [stack, safe.symm])
  have pointer (s : CPU) :
      (execute [Crypto.Poly1305.RISCV64.scalar (.add 8 0 10) 2,
        Crypto.Poly1305.RISCV64.scalar (.add 9 0 11) 2] s).reg 8#5 = s.reg 10#5 ∧
      (execute [Crypto.Poly1305.RISCV64.scalar (.add 8 0 10) 2,
        Crypto.Poly1305.RISCV64.scalar (.add 9 0 11) 2] s).reg 9#5 = s.reg 11#5 := by
    simp (config := {decide := true}) [execute, Crypto.Poly1305.RISCV64.scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      CPU.reg, CPU.advance, CPU.put]
  unfold encodeSaved encodeEntryCode
  rw [execute_append]
  exact ⟨(pointer saved).1.trans (origin _ (by decide)), (pointer saved).2.trans (origin _ (by decide))⟩

set_option maxRecDepth 8192 in
theorem encoderPowerMemory {base sp input output : Addr} {s : CPU}
    (entry : EncoderState base sp input output 32 s)
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem) :
    let t := execute encodePowerCall s
    CallerPowerMemory t ∧ BorrowedPhase scope.protected s t := by
  let t := execute encodePowerCall s
  let step := encodeCall_fromText .power entry.memory.text entry.pc entry.memory.even
  have branch : BorrowedPhase scope.protected s t :=
    borrowedSegmentFromPermissions step (by decide +kernel) (by decide +kernel) encodePower_decode rights
  have m := entry.memory.follow branch
  have args := encodeCall_args .power s
  have pc : t.pc = base + 784#64 := by
    rw [show t.pc = _ from args.pc, entry.pc, BitVec.add_assoc]
    rfl
  have link : (t.reg 1#5).toNat % 2 = 0 := by
    rw [show t.reg 1#5 = _ from args.link, entry.pc, BitVec.add_assoc]
    exact forwardEven base 50 m.even (by decide)
  have stack : t.reg 2#5 = sp := args.stack.trans entry.stack
  have privateSP : reservedStack t 64 = sp - 176#64 := by
    rw [reservedStack, stack]
  have point : t.reg 11#5 = input + 64#64 := by
    rw [show t.reg 11#5 = _ from args.left, EncodeCallKind.left, entry.pointee]
  have dst : t.reg 10#5 = t.reg 2#5 := by
    rw [show t.reg 10#5 = _ from args.destination, EncodeCallKind.destination, BitVec.add_zero, entry.stack, stack]
  have exponent : t.reg 12#5 = base + 2200#64 := by
    rw [show t.reg 12#5 = _ from args.right, EncodeCallKind.right, entry.pc, BitVec.add_assoc]
    rfl
  have text : CallerText powerInstructions t.pc 176 t := pc.symm ▸ m.power
  have mul : CallerText FieldOperation.mul.image (t.pc + 368#64) 660 t := by
    rw [pc, BitVec.add_assoc]
    exact m.mul
  have even : t.pc.toNat % 2 = 0 := by rw [pc]; exact forwardEven base 784 m.even (by decide)
  have gap (i : Fin 4) (j : Fin 8) : 32 ≤
      ((powerSnapshotStart t).reg 11#5 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val -
        snapshotBase (powerSnapshotStart t) 0).toNat := by
    have fit := i.isLt
    have small := j.isLt
    rw [powerSnapshot_source, point, snapshotBase, snapshot_start_stack, privateSP,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact m.powerInputGap ⟨8 * i.val + j.val, by omega⟩
  have source : PointByteArea t (t.reg 11#5) 32 := by rw [point]; exact m.point.slice 64 32 (by decide) (by decide) (by decide)
  have outputArea : PointByteArea t (t.reg 10#5) 32 := by
    rw [dst, stack]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using m.frame.slice 0 32 (by decide) (by decide) (by decide)
  refine ⟨⟨⟨text, even, privateSP.symm ▸ m.powerFrame, source⟩, mul, ?_, outputArea, dst, ?_, link, gap⟩, branch⟩
  · rw [privateSP]; exact m.powerScratch
  · intro j
    rw [exponent]; exact m.exponent j

def CallerEncoderPower (scope : Crypto.Baseline.BorrowScope) (s : CPU) : Prop :=
  ∃ _ : PowerPlacement (encodePowerEntry s),
    SegmentAccess encodeEntryImage encodeEntryCode s (encodeSaved s) ∧
    SegmentAccess encodePowerImage encodePowerCall (encodeSaved s) (encodePowerEntry s) ∧
    BorrowedPhase scope.protected s (encodeReciprocal s) ∧
    EncoderState s.pc (reservedStack s 96) (s.reg 11#5) (s.reg 10#5) 50 (encodeReciprocal s)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
theorem encoderPower_fromMemory {s : CPU}
    (mem : EncoderMemory s.pc (reservedStack s 96) (s.reg 11#5) (s.reg 10#5) s)
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem) :
    CallerEncoderPower scope s := by
  let t := encodePowerEntry s
  have frame := encodeEntry_fromMemory mem.text mem.even mem.frame
  have opening : BorrowedPhase scope.protected s (encodeSaved s) :=
    borrowedSegmentFromPermissions frame (by decide +kernel) (by decide +kernel) encodeEntry_decode rights
  have ptr := encoderPointers s
  have prepared : EncoderState s.pc (reservedStack s 96) (s.reg 11#5) (s.reg 10#5) 32 (encodeSaved s) :=
    ⟨mem.follow opening, savedCursor s, encodeSaved_stack s, ptr.2, ptr.1⟩
  have branch := encodeCall_fromText .power prepared.memory.text prepared.pc prepared.memory.even
  have accepted := encoderPowerMemory prepared (rights.preserved opening.permissions)
  have called : BorrowedPhase scope.protected s t := opening.trans accepted.2
  obtain ⟨power, abi, run⟩ := callerPower_fromMemory accepted.1 (rights.preserved called.permissions)
  have whole : BorrowedPhase scope.protected s (encodeReciprocal s) := called.trans run
  have input := encodeCall_args .power (encodeSaved s)
  have link : (encodeReciprocal s).pc = s.pc + 50#64 := by
    have cursor : t.reg 1#5 = s.pc + 50#64 := by
      rw [encodedPowerLink, savedCursor, BitVec.add_assoc]
      rfl
    exact abi.returns.trans cursor
  exact ⟨power, frame, branch, whole, ⟨mem.follow whole, link, abi.stack.trans (input.stack.trans prepared.stack),
    (abi.regs ⟨2, by decide⟩).trans (input.source.trans prepared.pointee),
    (abi.regs ⟨1, by decide⟩).trans (input.output.trans prepared.destination)⟩⟩

end Crypto.Ed25519.PublicKey.RISCV64
