import Models.KzgDomainImage
import Proofs.KzgRootsOfUnity.X86Code
import Proofs.KzgFrInverse.X86Entry

set_option autoImplicit false

namespace Crypto.Kzg.Domain.X86_64

open X86
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)
open Crypto.Poly1305.X86_64 (move)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.Kzg.RootsOfUnity.X86_64 (nearCall)

def rootsBase (base : Val) := base + BitVec.ofInt 64 x86RootsDelta
def reversalBase (base : Val) := base + BitVec.ofInt 64 x86ReversalDelta

def rootsCall := nearCall x86RootsDelta x86RootsCall
def reversalCall := nearCall x86ReversalDelta x86ReversalCall

def sizeArg : Instr := ⟨.mov .d (.reg .rsi) (.imm 4096#64), 5⟩
def itemArg : Instr := ⟨.mov .d (.reg .rdx) (.imm 32#64), 5⟩

def prepareRoots := Crypto.Kzg.FrInverse.X86_64.inverseFrame ++ [move .rbx .rdi, sizeArg]
def prepareReversal := [move .rdi .rbx, sizeArg, itemArg]
def finishCode := returnCode 8#64 4

def instructions : List Instr := prepareRoots ++ [rootsCall] ++ prepareReversal ++ [reversalCall] ++ finishCode

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0xbe, 0, 0x10, 0, 0] then some sizeArg
  else if bytes = #[0xba, 0x20, 0, 0, 0] then some itemArg
  else Crypto.Kzg.RootsOfUnity.X86_64.decodeChunk bytes

def decoded := decodeSequence decodeChunk Instr.len (byteLength x86Instructions) 0 x86Instructions
def instruction := instructionAt decoded

set_option maxRecDepth 12000 in
theorem code_exact : decoded.map (List.map Prod.snd) = some instructions := by
  decide +kernel

end Crypto.Kzg.Domain.X86_64
