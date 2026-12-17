import Models.KzgComputeBlobKzgProofImage
import Proofs.KzgRootsOfUnity.Qualified.X86Code
import Proofs.KzgFrInverse.X86Entry

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

open X86
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)
open Crypto.Poly1305.X86_64 (move)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (nearCall)

inductive Profile where
  | baseline
  | sha

def Profile.bytes : Profile → List (Array UInt8)
  | .baseline => x86Instructions
  | .sha => x86ShaInstructions

def inputAddress (base : Val) (delta : Int) := base + BitVec.ofInt 64 delta
def parseBase (base : Val) := base + BitVec.ofInt 64 x86ParseDelta
def parseCall := nearCall x86ParseDelta x86ParseCall
def validateBase (base : Val) := base + BitVec.ofInt 64 x86ValidateDelta
def validateCall := nearCall x86ValidateDelta x86ValidateCall
def openingBase (base : Val) := base + BitVec.ofInt 64 x86OpeningDelta
def openingCall := nearCall x86OpeningDelta x86OpeningCall
def hashBase (base : Val) := base + BitVec.ofInt 64 x86HashDelta
def hashCall := nearCall x86HashDelta x86HashCall
def compressBase (base : Val) := base + BitVec.ofInt 64 x86CompressDelta
def compressCall := nearCall x86CompressDelta x86CompressCall

def inputPointer (r : GPR) (delta : Int) (site : Nat) : Instr :=
  ⟨.lea .q r {ripRel := true, disp := BitVec.ofInt 64 (delta - site - 7)}, 7⟩

def enterCode : List Instr :=
  Crypto.Kzg.FrInverse.X86_64.inverseFrame ++
    [move .rbx .rdi,move .rbp .rsi,move .r12 .rdx,move .r13 .rcx,move .r14 .r8, ⟨.mov .q (.reg .rax) (.imm 0), 7⟩,
     ⟨.shift .shl .q (.reg .rax) (.imm8 13), 4⟩,
     ⟨.bin .add .q (.reg .rax) (.imm 2097152), 6⟩,
     ⟨.bin .cmp .q (.mem {base := some .r13}) (.reg .rax), 4⟩]
def capacityBranch : Instr := ⟨.jcc .b 156, 6⟩
def prepareValidate : List Instr :=
  [⟨.bin .add .q (.reg .r13) (.imm 8),4⟩,move .rdi .r12,⟨.lea .q .rsi {base := some .r13,disp := 131136},7⟩]
def testValidate : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
def invalidBranch : Instr := ⟨.jcc .ne 148,6⟩
def prepareParse : List Instr :=
  [move .rdx .r13,move .rdi .rbp,inputPointer .rsi x86CountDelta 90]
def testStatus : Instr := ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
def statusBranch : Instr := ⟨.jcc .ne 91, 2⟩
def prepareHash : List Instr :=
  [⟨.lea .q .rcx {base := some .r13,disp := 131072},7⟩,move .rdi .rbp,move .rsi .r12,
    ⟨.lea .q .rdx {base := some .r13,disp := 131280},7⟩,⟨.mov .q (.mem {base := some .rdx}) (.imm 131240),7⟩]
def prepareOpening : List Instr :=
  [move .rdi .rbx,move .rsi .r13,⟨.lea .q .rdx {base := some .r13,disp := 131072},7⟩,
   ⟨.lea .q .rcx {base := some .r13,disp := 131280},7⟩,
   ⟨.lea .q .r8 {base := some .r13,disp := 131136},7⟩,
   ⟨.lea .q .r9 {base := some .r13,disp := 131104},7⟩]
def prepareCompress : List Instr :=
  [⟨.lea .q .rdi {base := some .r13,disp := 131136},7⟩,⟨.lea .q .rsi {base := some .r14},3⟩]
def success : List Instr := [⟨.mov .d (.reg .rax) (.imm 0),5⟩]
def finishCode := returnCode 8#64 4
def shortCode : List Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩ :: finishCode

def invalidCode := ([⟨.mov .d (.reg .rax) (.imm 13),5⟩] : List Instr) ++ finishCode

def instructions := enterCode ++ [capacityBranch] ++ prepareValidate ++
  [validateCall, testValidate, invalidBranch] ++ prepareParse ++ [parseCall, testStatus, statusBranch] ++
  prepareHash ++ [hashCall] ++ prepareOpening ++ [openingCall] ++ prepareCompress ++
  [compressCall] ++ success ++ finishCode ++ shortCode ++ invalidCode

/-- REX.W + 05 id adds a sign-compressed little-endian imm32 to RAX. -/
def decodeChunk (b : Array UInt8) : Option Instr :=
  match b.toList with
  | [0x48,0x05,a,b,c,d] =>
    let n := a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat
    some ⟨.bin .add .q (.reg .rax) (.imm ((BitVec.ofNat 32 n).signExtend 64)),6⟩
  | _ => Crypto.Kzg.RootsOfUnity.Qualified.X86_64.decodeChunk b

def decoded (p : Profile) :=
  decodeSequence decodeChunk Instr.len (byteLength p.bytes) 0 p.bytes

def instruction (p : Profile) := instructionAt (decoded p)

set_option maxRecDepth 12000 in
theorem code_exact (p : Profile) : (decoded p).map (List.map Prod.snd) = some instructions := by
  cases p <;> decide +kernel

end Crypto.Kzg.ComputeBlobKzgProof.X86_64
