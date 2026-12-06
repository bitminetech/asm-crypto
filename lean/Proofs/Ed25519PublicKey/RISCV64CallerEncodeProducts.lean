import Proofs.Ed25519PublicKey.RISCV64CallerEncodePower

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64

def encoderProduct (y : Bool) : EncodeCallKind := if y then .yProduct else .xProduct

private theorem productDecode (y : Bool) (m : Machine) n (p : DecodeProfile m)
    (h : n < (encoderProduct y).image.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk (encoderProduct y).image m n := by
  cases y
  · exact encodeX_decode m n p h
  · exact encodeY_decode m n p h

def EncoderProductPlacement (y : Bool) (s : CPU) : Prop :=
  let k := encoderProduct y
  let t := execute k.program s
  SegmentAccess k.image k.program s t ∧
    SegmentAccess FieldOperation.mul.image FieldOperation.mul.program t (execute FieldOperation.mul.program t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem encoderProduct_fromMemory {base sp input output : Addr} (y : Bool) {s : CPU}
    (e : EncoderState base sp input output (encoderProduct y).offset s)
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem) :
    let k := encoderProduct y
    let t := execute k.program s
    let out := execute FieldOperation.mul.program t
    EncoderProductPlacement y s ∧ BorrowedPhase scope.protected s out ∧
      EncoderState base sp input output (k.offset + k.width) out ∧ (t.reg 1#5).toNat % 2 = 0 := by
  let k := encoderProduct y
  let t := execute k.program s
  let out := execute FieldOperation.mul.program t
  have call := encodeCall_fromText k e.memory.text e.pc e.memory.even
  have decoded : checkFragment k.image 0 k.program = true := by cases y <;> decide +kernel
  have valid : (k.image.all fun bytes => (decodeChunk bytes).any validPoly) = true := by cases y <;> decide +kernel
  have entered : BorrowedPhase scope.protected s t :=
    borrowedSegmentFromPermissions call decoded valid (productDecode y) rights
  have m := e.memory.follow entered
  have args := encodeCall_args k s
  have pc : t.pc = base + 1152#64 := by
    rw [show t.pc = _ from args.pc, e.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    cases y <;> rfl
  have stack : t.reg 2#5 = sp := args.stack.trans e.stack
  have link : t.reg 1#5 = base + BitVec.ofNat 64 (k.offset + k.width) := by
    rw [show t.reg 1#5 = _ from args.link, e.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have linkEven : (t.reg 1#5).toNat % 2 = 0 := by
    rw [link]
    exact forwardEven base _ m.even (by cases y <;> decide)
  have code : CallerText FieldOperation.mul.image t.pc 660 t := pc.symm ▸ m.mul
  have leftAddr : t.reg 11#5 = input + BitVec.ofNat 64 (if y then 32 else 0) := by
    rw [show t.reg 11#5 = _ from args.left]
    cases y
    · change s.reg 9#5 = input + 0#64
      rw [e.pointee, BitVec.add_zero]
    · change s.reg 9#5 + 32#64 = input + 32#64
      rw [e.pointee]
  have leftWin : PointByteArea t (t.reg 11#5) 32 := by
    rw [leftAddr]
    exact m.point.slice (if y then 32 else 0) 32 (by cases y <;> decide) (by cases y <;> decide) (by decide)
  have rightWin : PointByteArea t (t.reg 12#5) 32 := by
    have p : t.reg 12#5 = sp := args.right.trans (by cases y <;> exact e.stack)
    rw [p]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      using m.frame.slice 0 32 (by decide) (by decide) (by decide)
  have targetAddr : t.reg 10#5 = sp + BitVec.ofNat 64 (if y then 64 else 32) := by
    rw [show t.reg 10#5 = _ from args.destination]
    cases y <;> exact congrArg (· + _) e.stack
  have outWin : PointByteArea t (t.reg 10#5) 32 := by
    rw [targetAddr]
    exact m.frame.slice (if y then 64 else 32) 32 (by cases y <;> decide) (by cases y <;> decide) (by decide)
  have scratch : PointByteArea t (t.reg 2#5 - 64#64) 64 := by rw [stack]; exact m.mulScratch
  have even : t.pc.toNat % 2 = 0 := by rw [pc]; exact forwardEven base 1152 m.even (by decide)
  have place := fieldMul_fromAreas code even leftWin rightWin outWin scratch
  have body := field_borrowed .mul t place (rights.preserved entered.permissions)
  have all : BorrowedPhase scope.protected s out := entered.trans body
  have view := field_result .mul t linkEven
  exact ⟨⟨call, place⟩, all, ⟨e.memory.follow all, view.pc.trans link,
    (view.registers 2#5 (by decide)).trans stack,
    (view.registers 9#5 (by decide)).trans (args.source.trans e.pointee),
    (view.registers 8#5 (by decide)).trans (args.output.trans e.destination)⟩, linkEven⟩

def encoderFreeze (y : Bool) : EncodeCallKind := if y then .yFreeze else .xFreeze

private theorem freezeDecode (y : Bool) (m : Machine) n (p : DecodeProfile m)
    (h : n < (encoderFreeze y).image.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk (encoderFreeze y).image m n := by
  cases y
  · exact encodeFreezeX_decode m n p h
  · exact encodeFreezeY_decode m n p h

def EncoderFreezePlacement (y : Bool) (s : CPU) : Prop :=
  let k := encoderFreeze y
  let t := execute k.program s
  SegmentAccess k.image k.program s t ∧
    SegmentAccess freezeImage Crypto.Ed25519.Freeze.RISCV64.program t (freezeReturned t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem encoderFreeze_fromCaller {base sp input output : Addr} (y : Bool) {s : CPU}
    (e : EncoderState base sp input output (encoderFreeze y).offset s)
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem) :
    let k := encoderFreeze y
    let t := execute k.program s
    let out := freezeReturned t
    EncoderFreezePlacement y s ∧ BorrowedPhase scope.protected s out ∧
      EncoderState base sp input output (k.offset + k.width) out := by
  let k := encoderFreeze y
  let t := execute k.program s
  let out := freezeReturned t
  have call := encodeCall_fromText k e.memory.text e.pc e.memory.even
  have decoded : checkFragment k.image 0 k.program = true := by cases y <;> decide +kernel
  have valid : (k.image.all fun bytes => (decodeChunk bytes).any validPoly) = true := by cases y <;> decide +kernel
  have entered : BorrowedPhase scope.protected s t :=
    borrowedSegmentFromPermissions call decoded valid (freezeDecode y) rights
  have m := e.memory.follow entered
  have args := encodeCall_args k s
  have pc : t.pc = base + 960#64 := by
    rw [show t.pc = _ from args.pc, e.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    cases y <;> rfl
  have stack : t.reg 2#5 = sp := args.stack.trans e.stack
  have link : t.reg 1#5 = base + BitVec.ofNat 64 (k.offset + k.width) := by
    rw [show t.reg 1#5 = _ from args.link, e.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have linkEven : (t.reg 1#5).toNat % 2 = 0 := by
    rw [link]
    exact forwardEven base _ m.even (by cases y <;> decide)
  have code : CallerText freezeImage t.pc 186 t := pc.symm ▸ m.freeze
  have same : t.reg 11#5 = t.reg 10#5 := by
    rw [show t.reg 11#5 = _ from args.left, show t.reg 10#5 = _ from args.destination]
    cases y <;> rfl
  have targetAddr : t.reg 10#5 = sp + BitVec.ofNat 64 (if y then 64 else 32) := by
    rw [show t.reg 10#5 = _ from args.destination]
    cases y <;> exact congrArg (· + _) e.stack
  have area : PointByteArea t (t.reg 10#5) 32 := by
    rw [targetAddr]
    exact m.frame.slice (if y then 64 else 32) 32 (by cases y <;> decide) (by cases y <;> decide) (by decide)
  have even : t.pc.toNat % 2 = 0 := by rw [pc]; exact forwardEven base 960 m.even (by decide)
  have place := encoderFreeze_fromMemory code even (same.symm ▸ area) area
  have body := freezeCall_borrowed t place (rights.preserved entered.permissions)
  have all : BorrowedPhase scope.protected s out := entered.trans body
  have route : out.pc = t.reg 1#5 := by
    exact (Crypto.Ed25519.Freeze.RISCV64.serial t).2.1.trans (Crypto.Poly1305.RISCV64.align_link _ linkEven)
  have keep := Crypto.Ed25519.Freeze.RISCV64.native_registers t
  exact ⟨⟨call, place⟩, all, ⟨e.memory.follow all, route.trans link,
    (keep 2#5 (by decide)).trans stack, (keep 9#5 (by decide)).trans (args.source.trans e.pointee),
    (keep 8#5 (by decide)).trans (args.output.trans e.destination)⟩⟩

end Crypto.Ed25519.PublicKey.RISCV64
