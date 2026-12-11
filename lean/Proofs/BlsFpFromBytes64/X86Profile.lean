import Proofs.BlsFpMul.X86StandardCall
import Proofs.BlsFpMul.X86ADXCall

namespace Crypto.BlsFpFromBytes64.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.BlsFpMul (referenceValue negInverse)
open Crypto.BlsFpMul.Standard
open Crypto.BlsFpMul.X86_64 (DataPermitted)
open Crypto.BlsFpMul.X86_64.StandardCall (afterSave readLimbs savedBase)
open Crypto.HMACSHA256.ARM64 (writeWords)

inductive Profile where
  | baseline
  | adx

namespace Profile

def mulBytes : Profile → List (Array UInt8)
  | .baseline => x86Instructions
  | .adx => x86ADXInstructions

def mulDecode : Profile → Array UInt8 → Option Instr
  | .baseline => Crypto.Kzg.FrMul.X86_64.decodeChunk
  | .adx => Crypto.BlsFpMul.X86_64.ADX.decodeChunk

def modulusOffset : Profile → Nat
  | .baseline => x86ModulusOffset
  | .adx => x86ADXModulusOffset

def mulCode : Profile → List Instr
  | .baseline => Crypto.BlsFpMul.X86_64.StandardCall.stagedCode
  | .adx => Crypto.BlsFpMul.X86_64.ADX.stagedCode

def observeMul : Profile → List Instr → Cpu → List Event
  | .baseline => Crypto.BlsFpMul.X86_64.StandardCall.observe
  | .adx => Crypto.BlsFpMul.X86_64.ADX.observe

theorem observe_length (p : Profile) (code : List Instr) (s : Cpu) :
    (p.observeMul code s).length = code.length := by
  cases p
  · induction code generalizing s with
    | nil => rfl
    | cons i rest ih =>
      exact congrArg Nat.succ (ih (step i s))
  · induction code generalizing s with
    | nil => rfl
    | cons i rest ih =>
      exact congrArg Nat.succ (ih (step i s))

end Profile

def modulusAddress (p : Profile) (base : Val) : Val :=
  base + BitVec.ofNat 64 p.modulusOffset

structure MontgomeryInputs (p : Profile) (s : Cpu) (base : Val) : Prop where
  live : s.ms = none
  entry : s.rip = base
  pool : readLimbs (afterSave s).mem (modulusAddress p base) = Crypto.BlsFpNeg.modulusWords
  inverse : (afterSave s).mem.readSize .q (modulusAddress p base + 48#64) = BitVec.ofNat 64 negInverse
  right : (readLimbs (afterSave s).mem (s.regs.get .rsi)).value < modulus

structure MontgomeryResult (s out : Cpu) (answer : Words) : Prop where
  memory : byteView out.mem = writeWords (byteView (afterSave s).mem) (s.regs.get .rdx) (nthWord answer) 6
  live : out.ms = none
  returns : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  rbx : out.regs.get .rbx = s.regs.get .rbx
  value : answer.value = referenceValue
    (readLimbs (afterSave s).mem (s.regs.get .rdi)).value
    (readLimbs (afterSave s).mem (s.regs.get .rsi)).value

structure MontgomeryGrants (p : Profile) (a : Authority) (base : Val) (s : Cpu) : Prop where
  left : ∀ off width, off + width ≤ 48 → DataPermitted a ⟨false, s.regs.get .rdi + BitVec.ofNat 64 off, width⟩
  right : ∀ off width, off + width ≤ 48 → DataPermitted a ⟨false, s.regs.get .rsi + BitVec.ofNat 64 off, width⟩
  result : ∀ off width, off + width ≤ 48 → DataPermitted a ⟨true, s.regs.get .rdx + BitVec.ofNat 64 off, width⟩
  scratchRead : ∀ off, off + 8 ≤ 56 → DataPermitted a ⟨false, savedBase s + BitVec.ofNat 64 off, 8⟩
  scratchWrite : ∀ off, off + 8 ≤ 56 → DataPermitted a ⟨true, savedBase s + BitVec.ofNat 64 off, 8⟩
  link : DataPermitted a ⟨false, s.regs.get .rsp, 8⟩
  pool : ∀ off width, p.modulusOffset ≤ off → off + width ≤ p.modulusOffset + 56 →
    DataPermitted a ⟨false, base + BitVec.ofNat 64 off, width⟩

end Crypto.BlsFpFromBytes64.X86_64
