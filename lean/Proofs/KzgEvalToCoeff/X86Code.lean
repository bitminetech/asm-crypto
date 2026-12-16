import Models.KzgEvalToCoeffImage
import Proofs.KzgRootsOfUnity.Qualified.X86Code
import Proofs.KzgFrInverse.X86Entry

set_option autoImplicit false

namespace Crypto.Kzg.EvalToCoeff.X86_64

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

def Profile.reversalDelta : Profile → Int
  | .baseline => x86ReversalDelta
  | .sha => x86ShaReversalDelta

def Profile.reversalOrderDelta : Profile → Int
  | .baseline => x86ReversalOrderDelta
  | .sha => x86ShaReversalOrderDelta

def Profile.reversalStrideDelta : Profile → Int
  | .baseline => x86ReversalStrideDelta
  | .sha => x86ShaReversalStrideDelta

def inputAddress (base : Val) (delta : Int) := base + BitVec.ofInt 64 delta
def rootsBase (base : Val) := inputAddress base x86RootsDelta
def reversalBase (p : Profile) (base : Val) := inputAddress base p.reversalDelta

def rootsCall := nearCall x86RootsDelta x86RootsCall
def reversalCall (p : Profile) := nearCall p.reversalDelta x86ReversalCall

def inputPointer (r : GPR) (delta : Int) (site : Nat) : Instr :=
  ⟨.lea .q r {ripRel := true, disp := BitVec.ofInt 64 (delta - site - 7)}, 7⟩

def prepareRoots :=
  Crypto.Kzg.FrInverse.X86_64.inverseFrame ++
    [move .rbx .rdi, move .rbp .rsi, move .rdi .rbp, move .rsi .rdi, inputPointer .rdi x86RootsOrderDelta 26]

def prepareReversal (p : Profile) :=
  [move .rdi .rbx, inputPointer .rsi p.reversalOrderDelta 41, inputPointer .rdx p.reversalStrideDelta 48]

def fftBase (base : Val) := inputAddress base x86FftDelta
def fftCall := nearCall x86FftDelta x86FftCall

def prepareFft (p : Profile) :=
  [move .rdi .rbx, inputPointer .rsi p.reversalOrderDelta 63,
   move .rdx .rbp, inputPointer .rcx x86InverseDelta 73]

def finishCode := returnCode 8#64 4

def instructions (p : Profile) : List Instr :=
  prepareRoots ++ [rootsCall] ++ prepareReversal p ++ [reversalCall p] ++ prepareFft p ++ [fftCall] ++ finishCode

def decoded (p : Profile) :=
  decodeSequence decodeChunk Instr.len (byteLength p.bytes) 0 p.bytes

def instruction (p : Profile) := instructionAt (decoded p)

set_option maxRecDepth 12000 in
theorem code_exact (p : Profile) : (decoded p).map (List.map Prod.snd) = some (instructions p) := by
  cases p <;> decide +kernel

end Crypto.Kzg.EvalToCoeff.X86_64
