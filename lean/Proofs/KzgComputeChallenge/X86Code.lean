import Models.KzgComputeChallengeImage
import Proofs.KzgRootsOfUnity.Qualified.X86Code
import Proofs.KzgFrInverse.X86Entry

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.X86_64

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
def hashBase (base : Val) := base + BitVec.ofInt 64 x86HashDelta
def hashCall := nearCall x86HashDelta x86HashCall
def encodeBase (base : Val) := base + BitVec.ofInt 64 x86EncodeDelta
def encodeCall := nearCall x86EncodeDelta x86EncodeCall

def inputPointer (r : GPR) (delta : Int) (site : Nat) : Instr :=
  ⟨.lea .q r {ripRel := true, disp := BitVec.ofInt 64 (delta - site - 7)}, 7⟩

def enterCode : List Instr :=
  Crypto.Kzg.FrInverse.X86_64.inverseFrame ++
    [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx, move .r13 .rcx, ⟨.mov .q (.reg .rax) (.imm 0), 7⟩,
     ⟨.shift .shl .q (.reg .rax) (.imm8 13), 4⟩,
     ⟨.bin .add .q (.reg .rax) (.imm 2097152), 6⟩,
     ⟨.bin .cmp .q (.mem {base := some .r12}) (.reg .rax), 4⟩]
def capacityBranch : Instr := ⟨.jcc .b 115, 2⟩
def prepareParse : List Instr :=
  [⟨.lea .q .r14 {base := some .r12,disp := 8}, 5⟩,move .rdx .r14,move .rdi .rbx,
    inputPointer .rsi x86CountDelta 60]
def testStatus : Instr := ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
def statusBranch : Instr := ⟨.jcc .ne 73, 2⟩
def prepareValidate : List Instr := [move .rdi .rbp,⟨.lea .q .rsi {base := some .r14,disp := 131072},7⟩]
def testPoint : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
def pointBranch : Instr := ⟨.jcc .ne 88,2⟩
def prepareHash : List Instr :=
  [⟨.lea .q .rcx {base := some .r14,disp := 131216},7⟩,move .rdi .rbx,move .rsi .rbp,
    ⟨.lea .q .rdx {base := some .r14,disp := 131248},7⟩,⟨.mov .q (.mem {base := some .rdx}) (.imm 131240),7⟩]
def prepareEncode : List Instr :=
  [⟨.lea .q .rdi {base := some .r14,disp := 131216},7⟩,⟨.lea .q .rsi {base := some .r13},4⟩]
def success : List Instr := [⟨.mov .d (.reg .rax) (.imm 0),5⟩]
def finishCode := returnCode 8#64 4
def shortCode : List Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩ :: finishCode

def invalidCode := ([⟨.mov .d (.reg .rax) (.imm 13),5⟩] : List Instr) ++ finishCode

def instructions := enterCode ++ [capacityBranch] ++ prepareParse ++
  [parseCall, testStatus, statusBranch] ++ prepareValidate ++ [validateCall, testPoint, pointBranch] ++
  prepareHash ++ [hashCall] ++ prepareEncode ++ [encodeCall] ++ success ++ finishCode ++ shortCode ++ invalidCode

/-- REX.W + 05 id adds a sign-extended little-endian imm32 to RAX. -/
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

end Crypto.Kzg.ComputeChallenge.X86_64
