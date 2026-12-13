import Models.KzgShiftValsImage
import Proofs.KzgFrInverse.X86PowerSetup
import Proofs.KzgBitReversal.X86Code
import Proofs.ChaCha20.X86Code

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.X86_64

open X86
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)
open Crypto.HMACSHA256.X86_64 (saveSlots returnCode)
open Crypto.Kzg.FrInverse.X86_64 (copyOne)
open Crypto.Poly1305.X86_64 (move)

def multiplyBase (base : Val) := base + BitVec.ofInt 64 x86MultiplyDelta

def nearCall (site : Nat) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (x86MultiplyDelta - site - 5))), 5⟩

def loadCount : Instr := ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi}), 3⟩

def enter : List Instr :=
  (saveSlots.map fun (reg, len) => ⟨.push .q (.reg reg), len⟩) ++
    [⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩, move .rbx .rdi, loadCount, move .r12 .rdx]

def seedPower : List Instr :=
  [⟨.lea .q .rcx {ripRel := true, disp := BitVec.ofNat 64 (x86OneOffset - 0x17 - 7)}, 7⟩,
   ⟨.lea .q .rdx {base := some .rsp}, 4⟩] ++ copyOne ++ [⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩]

def testIndex : List Instr := [⟨.bin .cmp .q (.reg .r13) (.reg .rbp), 3⟩, ⟨.jcc .ae 102#64, 2⟩]

def valueAddress : List Instr :=
  [move .rdi .r13, ⟨.shift .shl .q (.reg .rdi) (.imm8 5), 4⟩,
   ⟨.bin .add .q (.reg .rdi) (.reg .rbx), 3⟩]

def valueOperands : List Instr := valueAddress ++
  [⟨.lea .q .rsi {base := some .rsp}, 4⟩, ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩]

def copyLimbPairs (r : GPR) (len : Nat) : List Instr :=
  [⟨.vload .dqu .x0 {base := some .rsp, disp := 32}, 6⟩, ⟨.vstore .dqu {base := some r} .x0, len⟩,
   ⟨.vload .dqu .x0 {base := some .rsp, disp := 48}, 6⟩, ⟨.vstore .dqu {base := some r, disp := 16} .x0, len + 1⟩]

def copyValue : List Instr := valueAddress ++ copyLimbPairs .rdi 4

def copyPower : List Instr := copyLimbPairs .rsp 5

def powerOperands : List Instr :=
  [⟨.lea .q .rdi {base := some .rsp}, 4⟩, ⟨.lea .q .rsi {base := some .r12}, 4⟩,
   ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩]

def nextIndex : List Instr :=
  [⟨.bin .add .q (.reg .r13) (.imm 1), 4⟩, ⟨.jmp (.rel (-107#64)), 2⟩]

def leave : List Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ :: returnCode 72#64 4

def code : List Instr :=
  enter ++ seedPower ++ testIndex ++ valueOperands ++ [nearCall x86ValueCall] ++
    copyValue ++ powerOperands ++ [nearCall x86PowerCall] ++ copyPower ++ nextIndex ++ leave

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  match Crypto.KzgBitReversal.X86_64.decodeChunk bytes with
  | some op => some op
  | none => match Crypto.Kzg.FrInverse.X86_64.decodeChunk bytes with
  | some op => some op
  | none => Crypto.ChaCha20.X86_64.decodeChunk bytes

def decoded := decodeSequence decodeChunk Instr.len (byteLength x86Instructions) 0 x86Instructions

def instruction := instructionAt decoded

theorem exact_code : decoded.map (List.map Prod.snd) = some code := by
  decide +kernel

end Crypto.Kzg.ShiftVals.X86_64
