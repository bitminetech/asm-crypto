import Models.Ed25519FePowImage
import Models.Ed25519FeMulImage
import Proofs.SHA512Block.X86SeedDecode
import Proofs.SHA512Block.X86SeedDirectCall
import Proofs.X86_64.FieldReplay
import Proofs.X25519Invert.X86Latch
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.Ed25519.FePow.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.SHA512Block.X86_64 (seedCall seedDecode)
open Crypto.X86_64.FieldReplay (decodeAt)

private def encoderMov (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩

private def encoderLea (dst base : GPR) (offset length : Nat) : Instr :=
  ⟨.lea .q dst {base := some base, disp := BitVec.ofNat 64 offset}, length⟩

private def operand (r : GPR) (offset : Nat) := Operand.mem {base := some r, disp := BitVec.ofNat 64 offset}

private def snapshotWord (src : GPR) (offset : Nat) : List Instr :=
  [⟨.mov .q (.reg .rax) (operand src offset), if offset = 0 then 3 else 4⟩,
    ⟨.mov .q (operand .rsp offset) (.reg .rax), if offset = 0 then 4 else 5⟩]

def powerProbeLoad : List Instr :=
  [encoderMov .rax .r12, ⟨.shift .shr .q (.reg .rax) (.imm8 6#8), 4⟩,
    ⟨.mov .q (.reg .rax) (.mem {base := some .r13, index := some .rax, scale := .s8}), 5⟩,
    ⟨.mov .d (.reg .rcx) (.reg .r12), 3⟩]

def powerShift : Instr := ⟨.shift .shr .q (.reg .rax) .cl, 3⟩

def powerOutputCode : List Instr := (List.range 4).flatMap fun i =>
  [⟨.mov .q (.reg .rax) (operand .rsp (32 + 8 * i)), 5⟩,
    ⟨.mov .q (operand .rbx (8 * i)) (.reg .rax), if i = 0 then 3 else 4⟩]

def powerSave := callerEnter 104#64 4
def powerRestore := returnCode 104#64 4

def powerSquareArgs : List Instr :=
  [encoderLea .rdx .rsp 64 5, encoderLea .rdi .rsp 32 5, encoderLea .rsi .rsp 32 5]

def powerProductArgs : List Instr :=
  [encoderLea .rdx .rsp 32 5, encoderLea .rdi .rsp 64 5, encoderMov .rsi .rsp]

def powerProbeTest : List Instr :=
  [⟨.bin .test .b (.reg .rax) (.imm 1#64), 2⟩, ⟨.jcc .e 20#64, 2⟩]

def powerProductJoin : Instr := ⟨.jmp (.rel 40#64), 2⟩

def powerSquareCopy : List Instr := (List.range 4).flatMap fun i =>
  [⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := BitVec.ofNat 64 (64 + 8 * i)}), 5⟩,
    ⟨.mov .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 (32 + 8 * i)}) (.reg .rax), 5⟩]

def powerLatchCode : List Instr :=
  [Crypto.X25519.Invert.X86_64.decrement, ⟨.jcc .ge (-108#64), 2⟩]

def powerDecode (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x7d, 0x94] then some ⟨.jcc .ge (-108#64), 2⟩
  else if bytes = #[0x48, 0xd3, 0xe8] then some powerShift
  else if bytes = #[0xa8, 0x01] then some ⟨.bin .test .b (.reg .rax) (.imm 1#64), 2⟩
  else seedDecode bytes

def powerSetup : List Instr :=
  [encoderMov .rbx .rdx, encoderMov .r13 .rsi] ++
  (List.range 4).flatMap (fun i => snapshotWord .rdi (8 * i)) ++
  (List.range 4).map (fun i => ⟨.mov .q
    (.mem {base := some .rsp, disp := BitVec.ofNat 64 (32+8 * i)})
    (.imm (if i = 0 then 1#64 else 0#64)), 9⟩) ++
  [⟨.mov .d (.reg .r12) (.imm 254#64), 6⟩]

def successStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

private def decodeRange (first count : Nat) := ((instructions.drop first).take count).mapM powerDecode

set_option maxRecDepth 8192 in
theorem power_decodes :
    decodeRange 0 7 = some powerSave ∧
    decodeRange 7 15 = some powerSetup ∧
    decodeRange 22 3 = some powerSquareArgs ∧
    decodeRange 26 4 = some powerProbeLoad ∧
    decodeRange 30 1 = some [powerShift] ∧
    decodeRange 31 2 = some powerProbeTest ∧
    decodeRange 33 3 = some powerProductArgs ∧
    decodeRange 37 1 = some [powerProductJoin] ∧
    decodeRange 38 8 = some powerSquareCopy ∧
    decodeRange 46 2 = some powerLatchCode ∧
    decodeRange 48 8 = some powerOutputCode ∧
    decodeRange 56 1 = some [successStatus] ∧
    decodeRange 57 8 = some powerRestore ∧
    decodeAt powerDecode instructions 111 = some (seedCall (BitVec.ofNat 64 multiplierOffset - 116#64)) ∧
    decodeAt powerDecode instructions 151 = some (seedCall (BitVec.ofNat 64 multiplierOffset - 156#64)) := by
  decide +kernel

theorem multiplier_bytes : multiplierInstructions = Crypto.Ed25519.FeMul.X86_64.instructions := rfl

end Crypto.Ed25519.FePow.X86_64
