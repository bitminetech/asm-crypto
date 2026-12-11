import Models.Ed25519PointMulImage
import Proofs.Ed25519PublicKey.X86SharedSnapshot
import Proofs.SHA512Block.X86SeedDirectCall

namespace Crypto.Ed25519.PointMul.X86_64

open X86
open Crypto.SHA512Block.X86_64 (seedDecode seedCall)
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.X86_64.FieldReplay (decodeAt)

open Crypto.Ed25519.PublicKey.X86_64 (snapshotWord)

def pointMulImage := instructions
def mulSave := callerEnter 392#64 7
def mulRestore := returnCode 392#64 7
def mulPointers : List Instr :=
  [⟨.mov .q (.reg .rbx) (.reg .rdx), 3⟩, ⟨.mov .q (.reg .rbp) (.reg .rdi), 3⟩]
def mulBaseSnapshot := (List.range 16).flatMap (fun i => snapshotWord .rsi (8*i) (256+8*i))
def neutralWord (j : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 (8*j)})
    (.imm (if j = 4 ∨ j = 8 then 1#64 else 0#64)), if j = 0 then 8 else 9⟩
def neutralCode := (List.range 16).map neutralWord
def mulIndexCode : List Instr := [⟨.mov .d (.reg .r12) (.imm 255#64), 6⟩]

def mulDoubleArgs : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩, ⟨.lea .q .rsi {base := some .rsp, disp := 128#64}, 8⟩]
def mulAddArgs : List Instr :=
  [⟨.lea .q .rdi {base := some .rsp, disp := 128#64}, 8⟩, ⟨.lea .q .rsi {base := some .rsp, disp := 256#64}, 8⟩,
    ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩]

def mulScalarShift : Instr := ⟨.shift .shr .d (.reg .rdx) .cl, 2⟩
def mulDecMask : Instr := ⟨.un .dec .q (.reg .rdx), 3⟩

def pointDecode (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0xd3, 0xea] then some mulScalarShift
  else if bytes = #[0x48, 0xff, 0xca] then some mulDecMask
  else if bytes = #[0x41, 0xff, 0xcc] then some ⟨.un .dec .d (.reg .r12), 3⟩
  else if bytes = #[0x7d, 0x97] then some ⟨.jcc .ge (-105#64), 2⟩
  else if bytes = #[0x76, 0xdf] then some ⟨.jcc .be (-33#64), 2⟩
  else seedDecode bytes

def mulMaskLoad : List Instr :=
  [⟨.mov .d (.reg .rax) (.reg .r12), 3⟩, ⟨.shift .shr .d (.reg .rax) (.imm8 3#8), 3⟩,
    ⟨.movx .zero .d .b .rdx (.mem {base := some .rbp, index := some .rax}), 5⟩,
    ⟨.mov .d (.reg .rcx) (.reg .r12), 3⟩, ⟨.bin .and .d (.reg .rcx) (.imm 7#64), 3⟩]

def mulMaskAnd : Instr := ⟨.bin .and .d (.reg .rdx) (.imm 1#64), 3⟩
def mulClearIndex : Instr := ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩
def mulMask := mulMaskLoad ++ [mulScalarShift, mulMaskAnd, mulDecMask, mulClearIndex]

def selectLeft : Operand := .mem {base := some .rsp, index := some .rcx}
def selectRight : Operand := .mem {base := some .rsp, index := some .rcx, disp := 128#64}

def mulSelectWord : List Instr :=
  [⟨.mov .q (.reg .rax) selectLeft, 4⟩, ⟨.mov .q (.reg .rsi) selectRight, 8⟩,
    ⟨.bin .xor .q (.reg .rsi) (.reg .rax), 3⟩, ⟨.bin .and .q (.reg .rsi) (.reg .rdx), 3⟩,
    ⟨.bin .xor .q (.reg .rax) (.reg .rsi), 3⟩, ⟨.mov .q selectLeft (.reg .rax), 4⟩,
    ⟨.bin .add .d (.reg .rcx) (.imm 8#64), 3⟩, ⟨.bin .cmp .d (.reg .rcx) (.imm 127#64), 3⟩,
    ⟨.jcc .be (-33#64), 2⟩]
def mulLatchCode : List Instr := [⟨.un .dec .d (.reg .r12), 3⟩, ⟨.jcc .ge (-105#64), 2⟩]

def pointOutputWord (i : Nat) : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := BitVec.ofNat 64 (8*i)}), if i = 0 then 4 else 5⟩,
    ⟨.mov .q (.mem {base := some .rbx, disp := BitVec.ofNat 64 (8*i)}) (.reg .rax), if i = 0 then 3 else 4⟩]
def mulOutputCode := (List.range 16).flatMap pointOutputWord ++ [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩]

set_option maxRecDepth 8192 in
theorem pointMul_decodes :
    (pointMulImage.take 7).mapM pointDecode = some mulSave ∧
    ((pointMulImage.drop 7).take 2).mapM pointDecode = some mulPointers ∧
    ((pointMulImage.drop 9).take 32).mapM pointDecode = some mulBaseSnapshot ∧
    ((pointMulImage.drop 41).take 16).mapM pointDecode = some neutralCode ∧
    ((pointMulImage.drop 57).take 1).mapM pointDecode = some mulIndexCode ∧
    ((pointMulImage.drop 58).take 2).mapM pointDecode = some mulDoubleArgs ∧
    decodeAt pointDecode pointMulImage 374 = some (seedCall (BitVec.ofNat 64 doubleOffset - 379#64)) ∧
    ((pointMulImage.drop 61).take 3).mapM pointDecode = some mulAddArgs ∧
    decodeAt pointDecode pointMulImage 398 = some (seedCall (BitVec.ofNat 64 addOffset - 403#64)) ∧
    ((pointMulImage.drop 65).take 9).mapM pointDecode = some mulMask ∧
    ((pointMulImage.drop 74).take 9).mapM pointDecode = some mulSelectWord ∧
    ((pointMulImage.drop 83).take 2).mapM pointDecode = some mulLatchCode ∧
    ((pointMulImage.drop 85).take 33).mapM pointDecode = some mulOutputCode ∧
    (pointMulImage.drop 118).mapM pointDecode = some mulRestore := by decide +kernel

end Crypto.Ed25519.PointMul.X86_64
