import Models.KzgExtendedCellsImage
import Proofs.KzgRootsOfUnity.Qualified.X86Code
import Proofs.KzgFrInverse.X86Entry

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ExtendedCells.X86_64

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

def enterCode : List Instr :=
  Crypto.Kzg.FrInverse.X86_64.inverseFrame ++
    [move .rbx .rsi, move .rbp .rdx, move .r12 .rcx,
     ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩, ⟨.mov .d (.reg .rax) (.imm 131072), 5⟩]

def padCode : List Instr :=
  [⟨.bin .sub .q (.reg .rax) (.imm 8), 4⟩,
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, index := some .rax}), 4⟩,
   ⟨.mov .q (.mem {base := some .rsi, index := some .rax}) (.reg .rdx), 4⟩,
   ⟨.mov .q (.mem {base := some .rsi, index := some .rax, disp := 131072}) (.reg .rcx), 8⟩]
def padBranch : Instr := ⟨.jcc .ne (-22#64), 2⟩

def prepareRoots := [move .rdi .rbp, move .rsi .rdi, inputPointer .rdi x86RootsOrderDelta 58]

def prepareReversal (p : Profile) :=
  [move .rdi .rbx, inputPointer .rsi p.reversalOrderDelta 98, inputPointer .rdx p.reversalStrideDelta 105]

def fftBase (base : Val) := inputAddress base x86FftDelta
def fftCall := nearCall x86FftDelta x86FftCall

def prepareFft (p : Profile) :=
  [move .rdi .rbx, inputPointer .rsi p.reversalOrderDelta 73,
   move .rdx .rbp, inputPointer .rcx x86InverseDelta 83]

def encodeBase (base : Val) := inputAddress base x86EncodeDelta
def encodeCall := nearCall x86EncodeDelta x86EncodeCall

def initEncode : List Instr := [⟨.mov .d (.reg .r13) (.imm 8192), 6⟩]
def prepareEncode := [move .rdi .rbx,move .rsi .r12]
def nextEncode : List Instr :=
  [⟨.bin .add .q (.reg .rbx) (.imm 32), 4⟩, ⟨.bin .add .q (.reg .r12) (.imm 32), 4⟩,
   ⟨.bin .sub .q (.reg .r13) (.imm 1), 4⟩]
def encodeBranch : Instr := ⟨.jcc .ne (-25#64), 2⟩

def finishCode := returnCode 8#64 4

def instructions (p : Profile) := enterCode ++ padCode ++ [padBranch] ++ prepareRoots ++
  [rootsCall] ++ prepareFft p ++ [fftCall] ++ prepareReversal p ++ [reversalCall p] ++
  initEncode ++ prepareEncode ++ [encodeCall] ++ nextEncode ++ [encodeBranch] ++ finishCode

def decoded (p : Profile) :=
  decodeSequence decodeChunk Instr.len (byteLength p.bytes) 0 p.bytes

def instruction (p : Profile) := instructionAt (decoded p)

set_option maxRecDepth 12000 in
theorem code_exact (p : Profile) : (decoded p).map (List.map Prod.snd) = some (instructions p) := by
  cases p <;> decide +kernel

end Crypto.Kzg.ExtendedCells.X86_64
