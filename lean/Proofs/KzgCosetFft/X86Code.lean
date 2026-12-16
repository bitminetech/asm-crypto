import Models.KzgCosetFftImage
import Proofs.KzgRootsOfUnity.Qualified.X86Code
import Proofs.KzgFrInverse.X86Entry

set_option autoImplicit false

namespace Crypto.Kzg.CosetFft.X86_64

open X86
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)
open Crypto.Poly1305.X86_64 (move)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (nearCall decodeChunk)

inductive Profile where
  | baseline
  | sha

def Profile.bytes : Profile → List (Array UInt8)
  | .baseline => x86Instructions
  | .sha => x86ShaInstructions

def inputAddress (base : Val) (delta : Int) := base + BitVec.ofInt 64 delta
def inputPointer (r : GPR) (delta : Int) (site : Nat) : Instr :=
  ⟨.lea .q r {ripRel := true, disp := BitVec.ofInt 64 (delta - site - 7)}, 7⟩

def fftBase (base : Val) := inputAddress base x86FftDelta
def shiftBase (base : Val) := inputAddress base x86ShiftDelta

def enterCode : List Instr :=
  Crypto.Kzg.FrInverse.X86_64.inverseFrame ++
    [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx, move .r13 .rcx,
     ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}), 3⟩,
     ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩]

def branch : Instr := ⟨.jcc .ne 31, 2⟩
def firstShift := [inputPointer .rdx x86ForwardFactor 34]
def secondFft := [move .rdi .rbx,move .rsi .rbp,move .rdx .r12,move .rcx .r13]
def skip : Instr := ⟨.jmp (.rel 23), 2⟩
def secondShift := [move .rdi .rbx,move .rsi .rbp,inputPointer .rdx x86InverseFactor 76]
def finishCode := returnCode 8#64 4

def instructions : List Instr :=
  enterCode ++ [branch] ++ firstShift ++ [nearCall x86ShiftDelta 41] ++ secondFft ++
  [nearCall x86FftDelta 58,skip,nearCall x86FftDelta 65] ++ secondShift ++
  [nearCall x86ShiftDelta 83] ++ finishCode

def decoded (p : Profile) :=
  decodeSequence decodeChunk Instr.len (byteLength p.bytes) 0 p.bytes

def instruction (p : Profile) := instructionAt (decoded p)

set_option maxRecDepth 12000 in
theorem code_exact (p : Profile) : (decoded p).map (List.map Prod.snd) = some instructions := by
  cases p <;> decide +kernel

end Crypto.Kzg.CosetFft.X86_64
