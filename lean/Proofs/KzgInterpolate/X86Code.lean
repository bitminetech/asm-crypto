import Models.KzgInterpolateImage
import Proofs.KzgRootsOfUnity.Qualified.X86Code
import Proofs.KzgFrInverse.X86Entry

set_option autoImplicit false

namespace Crypto.Kzg.Interpolate.X86_64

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

def Profile.rootsDelta : Profile → Int
  | .baseline => x86RootsDelta
  | .sha => x86ShaRootsDelta

def Profile.rootsOrderDelta : Profile → Int
  | .baseline => x86RootsOrderDelta
  | .sha => x86ShaRootsOrderDelta

def Profile.fftDelta : Profile → Int
  | .baseline => x86FftDelta
  | .sha => x86ShaFftDelta

def Profile.inverseDelta : Profile → Int
  | .baseline => x86InverseDelta
  | .sha => x86ShaInverseDelta

def Profile.invertDelta : Profile → Int
  | .baseline => x86InvertDelta
  | .sha => x86ShaInvertDelta

def Profile.shiftDelta : Profile → Int
  | .baseline => x86ShiftDelta
  | .sha => x86ShaShiftDelta

def inputAddress (base : Val) (delta : Int) := base + BitVec.ofInt 64 delta
def rootsBase (p : Profile) (base : Val) := inputAddress base p.rootsDelta
def reversalBase (p : Profile) (base : Val) := inputAddress base p.reversalDelta

def rootsCall (p : Profile) := nearCall p.rootsDelta x86RootsCall
def reversalCall (p : Profile) := nearCall p.reversalDelta x86ReversalCall

def inputPointer (r : GPR) (delta : Int) (site : Nat) : Instr :=
  ⟨.lea .q r {ripRel := true, disp := BitVec.ofInt 64 (delta - site - 7)}, 7⟩

def prepareRoots (p : Profile) :=
  Crypto.Kzg.FrInverse.X86_64.inverseFrame ++
    [move .rbx .rdi, move .r12 .rsi, move .rbp .rdx, move .rsi .rbp, inputPointer .rdi p.rootsOrderDelta 26]

def prepareReversal (p : Profile) :=
  [move .rdi .rbx, inputPointer .rsi p.reversalOrderDelta 41, inputPointer .rdx p.reversalStrideDelta 48]

def fftBase (p : Profile) (base : Val) := inputAddress base p.fftDelta
def fftCall (p : Profile) := nearCall p.fftDelta x86FftCall

def prepareFft (p : Profile) :=
  [move .rdi .rbx, inputPointer .rsi p.reversalOrderDelta 63,
   move .rdx .rbp, inputPointer .rcx p.inverseDelta 73]

def invertBase (p : Profile) (base : Val) := inputAddress base p.invertDelta
def invertCall (p : Profile) := nearCall p.invertDelta x86InvertCall
def prepareInvert : List Instr := [move .rdi .r12, ⟨.lea .q .rsi {base := some .rbp,disp := 2048},7⟩]
def shiftBase (p : Profile) (base : Val) := inputAddress base p.shiftDelta
def shiftCall (p : Profile) := nearCall p.shiftDelta x86ShiftCall
def prepareShift (p : Profile) : List Instr :=
  [move .rdi .rbx,inputPointer .rsi p.reversalOrderDelta 103,⟨.lea .q .rdx {base := some .rbp,disp := 2048},7⟩]

def finishCode := returnCode 8#64 4

def instructions (p : Profile) : List Instr :=
  prepareRoots p ++ [rootsCall p] ++ prepareReversal p ++ [reversalCall p] ++ prepareFft p ++ [fftCall p] ++
    prepareInvert ++ [invertCall p] ++ prepareShift p ++ [shiftCall p] ++ finishCode

def decoded (p : Profile) :=
  decodeSequence decodeChunk Instr.len (byteLength p.bytes) 0 p.bytes

def instruction (p : Profile) := instructionAt (decoded p)

set_option maxRecDepth 12000 in
theorem code_exact (p : Profile) : (decoded p).map (List.map Prod.snd) = some (instructions p) := by
  cases p <;> decide +kernel

end Crypto.Kzg.Interpolate.X86_64
