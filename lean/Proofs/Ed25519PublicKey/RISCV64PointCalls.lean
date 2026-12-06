import Models.Ed25519PublicKeyImage
import Proofs.SHA512Block.RISCV64FirstRoundCode
import Proofs.Poly1305.RISCV64Replay

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction)
open Crypto.Poly1305.RISCV64 (Op execute decodeChunk)
open Crypto.SHA512Block.RISCV64 (scalar)

inductive FieldOperation
  | add | sub | mul
  deriving DecidableEq

inductive PointOperation
  | addition | doubling

def PointOperation.code : PointOperation → List (Array UInt8)
  | .addition => Ed25519PublicKeyImage.RISCV64.point_add
  | .doubling => Ed25519PublicKeyImage.RISCV64.point_double

def PointOperation.fieldOffset : PointOperation → FieldOperation → Nat
  | .addition, .add => 2640
  | .addition, .sub => 2816
  | .addition, .mul => 1968
  | .doubling, .add => 2128
  | .doubling, .sub => 2304
  | .doubling, .mul => 1456

inductive DataArg where
  | stack (offset : Nat)
  | result (offset : Nat)
  deriving DecidableEq

def DataArg.base : DataArg → Reg
  | .stack _ => 2#5
  | .result _ => 8#5

def DataArg.offset : DataArg → Nat
  | .stack off | .result off => off

def DataArg.address (p : DataArg) (s : CPU) : Addr :=
  s.reg p.base + BitVec.ofNat 64 p.offset

def DataArg.setup (p : DataArg) (dst : Reg) : Op :=
  if p.offset = 0 then scalar (.add dst 0 p.base) 2 else
    scalar (.addi dst p.base (BitVec.ofNat 64 p.offset)) (if p.base = 2#5 then 2 else 4)

inductive RightArg where
  | data (location : DataArg)
  | twiceCoefficient

structure PointCall where
  firstParcel : Nat
  callOffset : Nat
  operation : FieldOperation
  destination : DataArg
  left : DataArg
  right : RightArg

def PointCall.prepare (call : PointCall) : List Op :=
  [call.destination.setup 10#5, call.left.setup 11#5] ++
    match call.right with
    | .data src => [src.setup 12#5]
    | .twiceCoefficient =>
      [scalar (.auipc 12 0x1000#64) 4, scalar (.addi 12 12 (-0x53c#64)) 4]

def PointCall.jal (f : PointOperation) (call : PointCall) : Op :=
  .core (.core (.jal 1#5 (BitVec.ofNat 64 (f.fieldOffset call.operation) - BitVec.ofNat 64 call.callOffset)))

def PointCall.checked (f : PointOperation) (call : PointCall) : Bool :=
  let ops := call.prepare ++ [call.jal f]
  let prefixWidth := ((f.code.take call.firstParcel).map Array.size).sum
  (prefixWidth + (call.prepare.map Op.width).sum == call.callOffset) &&
    ((f.code.drop call.firstParcel).take ops.length).mapM decodeChunk == some ops

def additionCalls : List PointCall := [
  ⟨79, 0x100, .sub, .stack 0x200, .stack 0x20, .data (.stack 0)⟩,
  ⟨83, 0x10a, .sub, .stack 0x220, .stack 0xa0, .data (.stack 0x80)⟩,
  ⟨87, 0x114, .mul, .stack 0x100, .stack 0x200, .data (.stack 0x220)⟩,
  ⟨91, 0x11e, .add, .stack 0x200, .stack 0x20, .data (.stack 0)⟩,
  ⟨95, 0x128, .add, .stack 0x220, .stack 0xa0, .data (.stack 0x80)⟩,
  ⟨99, 0x132, .mul, .stack 0x120, .stack 0x200, .data (.stack 0x220)⟩,
  ⟨103, 0x13c, .mul, .stack 0x140, .stack 0x60, .data (.stack 0xe0)⟩,
  ⟨107, 0x14c, .mul, .stack 0x140, .stack 0x140, .twiceCoefficient⟩,
  ⟨112, 0x156, .mul, .stack 0x160, .stack 0x40, .data (.stack 0xc0)⟩,
  ⟨116, 0x160, .add, .stack 0x160, .stack 0x160, .data (.stack 0x160)⟩,
  ⟨120, 0x16a, .sub, .stack 0x180, .stack 0x120, .data (.stack 0x100)⟩,
  ⟨124, 0x174, .sub, .stack 0x1a0, .stack 0x160, .data (.stack 0x140)⟩,
  ⟨128, 0x17e, .add, .stack 0x1c0, .stack 0x160, .data (.stack 0x140)⟩,
  ⟨132, 0x188, .add, .stack 0x1e0, .stack 0x120, .data (.stack 0x100)⟩,
  ⟨136, 0x192, .mul, .result 0, .stack 0x180, .data (.stack 0x1a0)⟩,
  ⟨140, 0x19e, .mul, .result 0x20, .stack 0x1c0, .data (.stack 0x1e0)⟩,
  ⟨144, 0x1aa, .mul, .result 0x60, .stack 0x180, .data (.stack 0x1e0)⟩,
  ⟨148, 0x1b6, .mul, .result 0x40, .stack 0x1a0, .data (.stack 0x1c0)⟩
]

def doublingCalls : List PointCall := [
  ⟨47, 0x84, .mul, .stack 0x80, .stack 0, .data (.stack 0)⟩,
  ⟨51, 0x8e, .mul, .stack 0xa0, .stack 0x20, .data (.stack 0x20)⟩,
  ⟨55, 0x98, .mul, .stack 0xc0, .stack 0x40, .data (.stack 0x40)⟩,
  ⟨59, 0xa2, .add, .stack 0xc0, .stack 0xc0, .data (.stack 0xc0)⟩,
  ⟨63, 0xac, .add, .stack 0xe0, .stack 0x80, .data (.stack 0xa0)⟩,
  ⟨67, 0xb6, .add, .stack 0x160, .stack 0, .data (.stack 0x20)⟩,
  ⟨71, 0xc0, .mul, .stack 0x160, .stack 0x160, .data (.stack 0x160)⟩,
  ⟨75, 0xca, .sub, .stack 0x100, .stack 0xe0, .data (.stack 0x160)⟩,
  ⟨79, 0xd4, .sub, .stack 0x120, .stack 0x80, .data (.stack 0xa0)⟩,
  ⟨83, 0xde, .add, .stack 0x140, .stack 0xc0, .data (.stack 0x120)⟩,
  ⟨87, 0xe8, .mul, .result 0, .stack 0x100, .data (.stack 0x140)⟩,
  ⟨91, 0xf4, .mul, .result 0x20, .stack 0x120, .data (.stack 0xe0)⟩,
  ⟨95, 0x100, .mul, .result 0x60, .stack 0x100, .data (.stack 0xe0)⟩,
  ⟨99, 0x10c, .mul, .result 0x40, .stack 0x140, .data (.stack 0x120)⟩
]

set_option maxRecDepth 16384 in
theorem addition_calls_checked : additionCalls.all (PointCall.checked .addition) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem doubling_calls_checked : doublingCalls.all (PointCall.checked .doubling) = true := by
  decide +kernel

def isFieldCall (op : Op) : Bool :=
  match op with
  | .core (.core (.jal 1#5 _)) => true
  | _ => false

def callOffsets (code : List (Array UInt8)) : List Nat :=
  let finish := code.foldl (fun (off, calls) bytes =>
    if (decodeChunk bytes).any isFieldCall then (off + bytes.size, off :: calls)
    else (off + bytes.size, calls)) (0, [])
  finish.2.reverse

set_option maxRecDepth 16384 in
theorem addition_calls_complete :
    callOffsets (PointOperation.code .addition) = additionCalls.map PointCall.callOffset := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem doubling_calls_complete :
    callOffsets (PointOperation.code .doubling) = doublingCalls.map PointCall.callOffset := by
  decide +kernel

private theorem setup_write (a : DataArg) (dst : Reg) (s : CPU) :
    (a.setup dst).step s =
      (s.advance ((a.setup dst).width)).put dst (a.address s) := by
  by_cases zero : a.offset = 0
  · simp [DataArg.setup, zero, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, DataArg.address,
      Op.width, Crypto.ChaCha20.RISCV64.Op.width, Crypto.HMACSHA256.RISCV64.Op.width,
      show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]
  · simp [DataArg.setup, zero, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, DataArg.address,
      Op.width, Crypto.ChaCha20.RISCV64.Op.width, Crypto.HMACSHA256.RISCV64.Op.width]

private theorem setup_keeps_address (a b : DataArg) (dst : Reg) (s : CPU)
    (different : b.base ≠ dst) :
    b.address ((a.setup dst).step s) = b.address s := by
  rw [setup_write]
  have nonzero : b.base ≠ 0 := by cases b <;> simp (config := {decide := true}) [DataArg.base]
  simp only [DataArg.address, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    if_neg nonzero, if_neg different]

/-- The three checked ABI arguments of an ordinary point-arithmetic field call. -/
theorem prepare_data_args (call : PointCall) (src : DataArg) (right : call.right = .data src) (s : CPU) :
    let out := execute call.prepare s
    out.reg 10#5 = call.destination.address s ∧ out.reg 11#5 = call.left.address s ∧
      out.reg 12#5 = src.address s := by
  let a := (call.destination.setup 10#5).step s
  let b := (call.left.setup 11#5).step a
  have travel : execute call.prepare s = (src.setup 12#5).step b := by
    simp [PointCall.prepare, right, execute, a, b]
  have left : call.left.address a = call.left.address s :=
    setup_keeps_address _ _ _ _ (by cases call.left <;> simp (config := {decide := true}) [DataArg.base])
  have source : src.address b = src.address s := by
    change src.address ((call.left.setup 11#5).step a) = src.address s
    rw [setup_keeps_address _ _ _ _ (by cases src <;> simp (config := {decide := true}) [DataArg.base])]
    exact setup_keeps_address _ _ _ _ (by cases src <;> simp (config := {decide := true}) [DataArg.base])
  have a0 : a.reg 10#5 = call.destination.address s := by
    change ((call.destination.setup 10#5).step s).reg 10#5 = _
    rw [setup_write]
    simp
  have pair : b.reg 10#5 = call.destination.address s ∧ b.reg 11#5 = call.left.address s := by
    change ((call.left.setup 11#5).step a).reg 10#5 = _ ∧
      ((call.left.setup 11#5).step a).reg 11#5 = _
    rw [setup_write]
    simp (config := {decide := true}) [a0, left]
  rw [travel, setup_write]
  simp (config := {decide := true}) [pair.1, pair.2, source]

def coefficientArgument (call : PointCall) (s : CPU) : Addr :=
  s.pc + BitVec.ofNat 64 ((call.destination.setup 10#5).width + (call.left.setup 11#5).width) +
    0x1000#64 - 0x53c#64

/-- The point-add multiplier uses the independently measured PC-relative
address of the linked twice-coefficient literal. -/
theorem prepare_coefficient_arg (call : PointCall) (literal : call.right = .twiceCoefficient)
    (s : CPU) :
    let out := execute call.prepare s
    out.reg 10#5 = call.destination.address s ∧ out.reg 11#5 = call.left.address s ∧
      out.reg 12#5 = coefficientArgument call s := by
  let a := (call.destination.setup 10#5).step s
  let b := (call.left.setup 11#5).step a
  let pcHigh := scalar (.auipc 12 0x1000#64) 4
  let pcLow := scalar (.addi 12 12 (-0x53c#64)) 4
  have travel : execute call.prepare s = pcLow.step (pcHigh.step b) := by
    simp [PointCall.prepare, literal, execute, a, b, pcHigh, pcLow]
  have left : call.left.address a = call.left.address s :=
    setup_keeps_address _ _ _ _ (by cases call.left <;> simp (config := {decide := true}) [DataArg.base])
  have a0 : a.reg 10#5 = call.destination.address s := by
    change ((call.destination.setup 10#5).step s).reg 10#5 = _
    rw [setup_write]
    simp
  have pair : b.reg 10#5 = call.destination.address s ∧ b.reg 11#5 = call.left.address s := by
    change ((call.left.setup 11#5).step a).reg 10#5 = _ ∧
      ((call.left.setup 11#5).step a).reg 11#5 = _
    rw [setup_write]
    simp (config := {decide := true}) [a0, left]
  have pc : b.pc = s.pc + BitVec.ofNat 64 ((call.destination.setup 10#5).width +
      (call.left.setup 11#5).width) := by
    unfold b a
    rw [setup_write, setup_write, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance,
      Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, BitVec.add_assoc, BitVec.ofNat_add]
  rw [travel]
  simp (config := {decide := true}) [pcHigh, pcLow, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, pair.1, pair.2, pc,
    coefficientArgument, BitVec.sub_eq_add_neg]

structure PointCallSetupView (call : PointCall) (s out : CPU) : Prop where
  mem : out.mem = s.mem
  pc : out.pc = s.pc + BitVec.ofNat 64 (call.prepare.map Op.width).sum
  regs : ∀ r : Reg, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → out.reg r = s.reg r

private theorem reg_put_keeps (s : CPU) (r q : Reg) (v : Addr) (neq : r ≠ q) :
    (s.put q v).reg r = s.reg r := by
  rw [Crypto.RISCV64.reg_put, if_neg neq]
  split
  · rename_i zero
    rw [zero, Crypto.RISCV64.reg_zero]
  · rfl

theorem prepare_context (call : PointCall) (s : CPU) : PointCallSetupView call s (execute call.prepare s) := by
  cases right : call.right with
  | data third =>
    have code : call.prepare = [call.destination.setup 10#5, call.left.setup 11#5, third.setup 12#5] := by
      simp [PointCall.prepare, right]
    rw [code]
    have shape : execute [call.destination.setup 10#5, call.left.setup 11#5, third.setup 12#5] s =
        (third.setup 12#5).step ((call.left.setup 11#5).step ((call.destination.setup 10#5).step s)) := rfl
    rw [shape, setup_write, setup_write, setup_write]
    refine ⟨rfl, ?_, ?_⟩
    · simp only [code, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, BitVec.ofNat_add, BitVec.add_assoc]
    · intro r a b c
      simp only [reg_put_keeps _ r _ _ c, reg_put_keeps _ r _ _ b, reg_put_keeps _ r _ _ a,
        Crypto.RISCV64.reg_advance]
  | twiceCoefficient =>
    let first := (call.left.setup 11#5).step ((call.destination.setup 10#5).step s)
    have shape : execute call.prepare s =
        ((first.advance 4).put 12#5 (first.pc + 0x1000#64) |>.advance 4).put 12#5
          (first.pc + 0x1000#64 + (-0x53c#64)) := by
      simp (config := {decide := true}) [PointCall.prepare, right, first, execute, scalar, Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
    rw [shape]
    refine ⟨?_, ?_, ?_⟩
    · change first.mem = s.mem
      unfold first
      rw [setup_write, setup_write]
      rfl
    · simp only [PointCall.prepare, right, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero, first, setup_write,
        Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    · intro r a b c
      simp only [reg_put_keeps _ r _ _ c, Crypto.RISCV64.reg_advance, first, setup_write,
        reg_put_keeps _ r _ _ b, reg_put_keeps _ r _ _ a]

theorem field_jal_target (f : PointOperation) (call : PointCall) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 call.callOffset) :
    let out := (call.jal f).step s
    out.pc = base + BitVec.ofNat 64 (f.fieldOffset call.operation) ∧
      out.reg 1#5 = s.pc + 4#64 ∧ out.mem = s.mem ∧
      ∀ r, r ≠ 1#5 → out.reg r = s.reg r := by
  have branch : (call.jal f).step s = ({s with pc := s.pc +
      (BitVec.ofNat 64 (f.fieldOffset call.operation) - BitVec.ofNat 64 call.callOffset)} : CPU).put
      1#5 (s.pc + 4#64) := rfl
  rw [branch]
  refine ⟨?_, ?_, rfl, ?_⟩
  · rw [Crypto.RISCV64.pc_put]
    change s.pc + _ = _
    rw [pc, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 call.callOffset), BitVec.sub_add_cancel]
  · simp
  · intro r kept
    rw [Crypto.RISCV64.reg_put, if_neg kept]
    split
    · rename_i zero
      rw [zero, Crypto.RISCV64.reg_zero]
    · rfl

end Crypto.Ed25519.PublicKey.RISCV64
