import Models.KzgBlobToKzgCommitmentImage
import Proofs.KzgRootsOfUnity.Qualified.X86Code
import Proofs.KzgFrInverse.X86Entry

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.X86_64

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
def lincombBase (base : Val) := base + BitVec.ofInt 64 x86LincombDelta
def lincombCall := nearCall x86LincombDelta x86LincombCall
def compressBase (base : Val) := base + BitVec.ofInt 64 x86CompressDelta
def compressCall := nearCall x86CompressDelta x86CompressCall

def inputPointer (r : GPR) (delta : Int) (site : Nat) : Instr :=
  ⟨.lea .q r {ripRel := true, disp := BitVec.ofInt 64 (delta - site - 7)}, 7⟩

def enterCode : List Instr :=
  Crypto.Kzg.FrInverse.X86_64.inverseFrame ++
    [move .rbx .rdi,move .rbp .rsi,move .r12 .rdx,move .r13 .rcx, ⟨.mov .q (.reg .rax) (.imm 0), 7⟩,
     ⟨.shift .shl .q (.reg .rax) (.imm8 13), 4⟩,
     ⟨.bin .add .q (.reg .rax) (.imm 2097152), 6⟩,
     ⟨.bin .cmp .q (.mem {base := some .r12}) (.reg .rax), 4⟩]
def capacityBranch : Instr := ⟨.jcc .b 130, 6⟩
def prepareParse : List Instr :=
  [⟨.lea .q .r14 {base := some .r12,disp := 8}, 5⟩,move .rdx .r14,move .rdi .rbp,
    inputPointer .rsi x86CountDelta 64]
def testStatus : Instr := ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
def statusBranch : Instr := ⟨.jcc .ne 88, 2⟩
def allocate : List Instr :=
  [⟨.lea .q .rdi {base := some .r14,disp := 131072},7⟩,⟨.lea .q .rsi {base := some .rbx},3⟩,
    move .rdx .r14,⟨.mov .d (.reg .rcx) (.imm 4096),5⟩,⟨.lea .q .r8 {base := some .r14,disp := 131216},7⟩]
def headers : List Instr :=
  [⟨.mov .q (.mem {base := some .r8}) (.reg .rcx),3⟩,⟨.shift .shl .q (.reg .rcx) (.imm8 5),4⟩,
    ⟨.bin .add .q (.reg .rcx) (.imm 37160),7⟩,⟨.mov .q (.mem {base := some .r8,disp := 8}) (.reg .rcx),4⟩]
def arguments : List Instr :=
  [move .r9 .rdi,move .rdi .rsi,move .rsi .rdx,move .rdx .r8,
    ⟨.lea .q .rcx {base := some .r8,disp := 8},4⟩,move .r8 .r9]
def prepareLincomb := allocate ++ headers ++ arguments
def prepareCompress : List Instr :=
  [⟨.lea .q .rdi {base := some .r14,disp := 131072},7⟩,⟨.lea .q .rsi {base := some .r13},4⟩]
def success : List Instr := [⟨.mov .d (.reg .rax) (.imm 0),5⟩]
def finishCode := returnCode 8#64 4
def shortCode : List Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩ :: finishCode

def instructions := enterCode ++ [capacityBranch] ++ prepareParse ++
  [parseCall, testStatus, statusBranch] ++ prepareLincomb ++ [lincombCall] ++ prepareCompress ++
  [compressCall] ++ success ++ finishCode ++ shortCode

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

end Crypto.Kzg.BlobToKzgCommitment.X86_64
