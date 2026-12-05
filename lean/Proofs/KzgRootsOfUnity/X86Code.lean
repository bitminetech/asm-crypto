import Models.KzgRootsOfUnityImage
import Proofs.KzgFrPow.X86Equal
import Proofs.KzgBitReversal.X86Code

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.X86_64

open X86
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)
open Crypto.Kzg.FrInverse.X86_64 (powerFrame copyOne)
open Crypto.Poly1305.X86_64 (move flow)
open Crypto.HMACSHA256.X86_64 (returnCode)

def fromU64Base (base : Val) := base + BitVec.ofInt 64 x86FromU64Delta
def powerBase (base : Val) := base + BitVec.ofInt 64 x86PowerDelta
def multiplyBase (base : Val) := base + BitVec.ofInt 64 x86MultiplyDelta

def nearCall (relative : Int) (site : Nat) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (relative - site - 5))), 5⟩

def bsr : Instr := ⟨.bitcnt .bsr .q .rcx (.reg .rbp), 4⟩
def shrd (d s : GPR) : Instr := ⟨.dshift .shrd .q (.reg d) s .cl, 4⟩
def shrTop : Instr := ⟨.shift .shr .q (.reg .r11) .cl, 3⟩

def loadWord (d : GPR) (off pc : Nat) : Instr :=
  ⟨.mov .q (.reg d) (.mem {ripRel := true, disp := BitVec.ofNat 64 (x86ExponentOffset + off - pc - 7)}), 7⟩

def storeWord (r : GPR) (offset width : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 offset}) (.reg r), width⟩

def enter := powerFrame ++ [move .rbx .rdi, move .rbp .rsi]
def exponentLoads := [loadWord .r8 0 0x18, loadWord .r9 8 0x1f, loadWord .r10 16 0x26, loadWord .r11 24 0x2d]
def exponentShift := [shrd .r8 .r9, shrd .r9 .r10, shrd .r10 .r11, shrTop]
def exponentStores := [storeWord .r8 0 4, storeWord .r9 8 5, storeWord .r10 16 5, storeWord .r11 24 5]

def stackAddress (r : GPR) (disp : Val) (width : Nat := 5) : Instr :=
  ⟨.lea .q r {base := some .rsp, disp := disp}, width⟩

def prepareGenerator := [stackAddress .rdi 32, ⟨.mov .d (.reg .rsi) (.imm 7), 5⟩]
def preparePower := [stackAddress .rdi 32, stackAddress .rsi 32, stackAddress .rdx 0 4]

def firstWord := [
  ⟨.lea .q .rcx {ripRel := true, disp := BitVec.ofNat 64 (x86OneOffset - 0x78 - 7)}, 7⟩,
  ⟨.lea .q .rdx {base := some .rbx}, 3⟩] ++ copyOne ++ [⟨.mov .d (.reg .r12) (.imm 1), 6⟩]

def testIndex : List Instr := [⟨.bin .cmp .q (.reg .r12) (.reg .rbp), 3⟩, ⟨.jcc .ae 30#64, 2⟩]

def loopArguments : List Instr :=
  [move .rdi .r12, ⟨.shift .shl .q (.reg .rdi) (.imm8 5), 4⟩,
   ⟨.bin .add .q (.reg .rdi) (.reg .rbx), 3⟩,
   ⟨.lea .q .rsi {base := some .rdi, disp := -32#64}, 4⟩, stackAddress .rdx 32]

def advanceIndex : List Instr :=
  [⟨.bin .add .q (.reg .r12) (.imm 1), 4⟩, ⟨.jmp (.rel (-35#64)), 2⟩]

def exit := returnCode 72#64 4

def instructions : List Instr :=
  enter ++ [bsr] ++ exponentLoads ++ exponentShift ++ exponentStores ++ prepareGenerator ++
    [nearCall x86FromU64Delta x86FromU64Call] ++ preparePower ++ [nearCall x86PowerDelta x86PowerCall] ++
    firstWord ++ testIndex ++ loopArguments ++ [nearCall x86MultiplyDelta x86MultiplyCall] ++ advanceIndex ++ exit

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x4d, 0x0f, 0xad, 0xc8] then some (shrd .r8 .r9)
  else if bytes = #[0x4d, 0x0f, 0xad, 0xd1] then some (shrd .r9 .r10)
  else if bytes = #[0x4d, 0x0f, 0xad, 0xda] then some (shrd .r10 .r11)
  else if bytes = #[0x49, 0xd3, 0xeb] then some shrTop
  else
    match Crypto.KzgBitReversal.X86_64.decodeChunk bytes with
    | some op => some op
    | none => Crypto.Kzg.FrInverse.X86_64.decodeChunk bytes

def decoded := decodeSequence decodeChunk Instr.len (byteLength x86Instructions) 0 x86Instructions
def instruction := instructionAt decoded

set_option maxRecDepth 8192 in
theorem code_exact : decoded.map (List.map Prod.snd) = some instructions := by
  decide +kernel

end Crypto.Kzg.RootsOfUnity.X86_64
