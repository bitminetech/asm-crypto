import Proofs.BlsG1Uncompress.X86CompleteFamily
import Proofs.BlsG1Uncompress.X86ProfileHeader
import Proofs.BlsG1Uncompress.ARMImageLiterals

set_option maxRecDepth 20000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (DataByte byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Uncompress.ARM64 (Literal imageLiteralWords)

abbrev callerInput (s : Cpu) : Region := ⟨s.regs.get .rdi, 48⟩
abbrev callerOutput (s : Cpu) : Region := ⟨s.regs.get .rsi, 144⟩
abbrev callerFrame (s : Cpu) : Region := ⟨s.regs.get .rsp - 1368#64, 1368⟩
abbrev callerLink (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def profileParserTarget (fast : Bool) (base : Val) : Val :=
  if fast then adxParseAt base else standardParseAt base

def imageRegion (fast : Bool) (base : Val) (i : CompleteImage fast) : Region :=
  let family := completeFamily fast base
  ⟨family.address i, byteLength (family.bytes i)⟩

def linkedCode (fast : Bool) (base p : Val) : Prop :=
  ∃ i, (imageRegion fast base i).Contains p

def linkedLiteral (fast : Bool) (base : Val) : Literal → Region
  | .one => ⟨base + BitVec.ofNat 64 x86OneDelta, 48⟩
  | .four => ⟨base + BitVec.ofNat 64 x86FourDelta, 48⟩
  | .parserRadix =>
    if fast then Crypto.BlsFpFromBytes.StandardADXX86_64.radixRegion (profileParserTarget fast base)
    else Crypto.BlsFpFromBytes.StandardX86_64.radixRegion (profileParserTarget fast base)
  | .parserModulus =>
    if fast then Crypto.BlsFpFromBytes.StandardADXX86_64.constantsRegion (profileParserTarget fast base)
    else Crypto.BlsFpFromBytes.StandardX86_64.constantsRegion (profileParserTarget fast base)
  | .parserCompare =>
    if fast then Crypto.BlsFpFromBytes.StandardADXX86_64.parserRegion (profileParserTarget fast base)
    else Crypto.BlsFpFromBytes.StandardX86_64.parserRegion (profileParserTarget fast base)
  | .addModulus => ⟨afterCubeTarget base .add +
      BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.x86ModulusOffset, 48⟩
  | .rootExponent => Crypto.BlsFpSqrt.X86_64.Standard.exponentArea (afterCubeTarget base .sqrt)
  | .rootOne => Crypto.BlsFpSqrt.X86_64.Standard.oneArea fast (afterCubeTarget base .sqrt)
  | .rootModulus | .multiplyModulus =>
    Crypto.BlsFpSqrt.X86_64.Standard.poolArea fast (afterCubeTarget base .sqrt)
  | .signModulus =>
    if fast then Crypto.BlsFpSignBit.X86_64.ADX.constantsRegion (afterCubeTarget base .sign)
    else Crypto.BlsFpSignBit.X86_64.StandardCall.constantsRegion (afterCubeTarget base .sign)
  | .signChildModulus =>
    if fast then Crypto.BlsFpSignBit.X86_64.ADX.childConstantsRegion (afterCubeTarget base .sign)
    else Crypto.BlsFpSignBit.X86_64.StandardCall.childConstantsRegion (afterCubeTarget base .sign)
  | .negModulus => ⟨negateAt fast base + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.x86ModulusOffset, 48⟩

def callerScope (fast : Bool) (base : Val) (s : Cpu) : BorrowScope where
  shared p := (callerInput s).Contains p ∨ (callerLink s).Contains p ∨ linkedCode fast base p ∨
    ∃ k, (linkedLiteral fast base k).Contains p
  exclusive p := (callerFrame s).Contains p ∨ (callerOutput s).Contains p

def callerAuthority (fast : Bool) (base : Val) (s : Cpu) (rights : Authority) : Authority :=
  parserAuthority rights (callerScope fast base s) (linkedCode fast base)

def callerReadAt (fast : Bool) (base : Val) (s : Cpu) (p : Val) : Prop :=
  (callerInput s).Contains p ∨ (callerLink s).Contains p ∨
    (∃ k, (linkedLiteral fast base k).Contains p) ∨ (callerFrame s).Contains p

theorem callerReadAt.protected {fast base s p} (h : callerReadAt fast base s p) :
    (callerScope fast base s).protected p := by
  rcases h with input | link | literal | frame
  · exact .inl (.inl input)
  · exact .inl (.inr (.inl link))
  · exact .inl (.inr (.inr (.inr literal)))
  · exact .inr (.inl frame)

structure CallerImage (fast : Bool) (base : Val) (s : Cpu) : Prop where
  code : ∀ i, loaded ((completeFamily fast base).bytes i) ((completeFamily fast base).address i) s
  codeValid : ∀ i, (imageRegion fast base i).Valid
  literalValid : ∀ k, (linkedLiteral fast base k).Valid
  literalAligned : ∀ k, (linkedLiteral fast base k).base.toNat % 8 = 0
  words : ∀ k, readWords (byteView s.mem) (linkedLiteral fast base k).base = imageLiteralWords k
  inverse : ∀ k ∈ [Literal.parserModulus, .multiplyModulus, .rootModulus, .signModulus, .signChildModulus],
    s.mem.readSize .q ((linkedLiteral fast base k).base + 48#64) =
      BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

structure CallerResources (fast : Bool) (base : Val) (rights : Authority) (s : Cpu) : Prop where
  image : CallerImage fast base s
  entry : s.rip = base
  live : s.ms = none
  stackAvailable : 1368 ≤ (s.regs.get .rsp).toNat
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  returnTarget : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  inputValid : (callerInput s).Valid
  outputValid : (callerOutput s).Valid
  linkValid : (callerLink s).Valid
  stackOutput : (callerFrame s).Disjoint (callerOutput s)
  separate : ∀ p, (callerScope fast base s).exclusive p → ¬(callerScope fast base s).shared p
  canonicalBorrow : ∀ p, (callerScope fast base s).protected p → canonical p = true
  readBorrow : ∀ p, callerReadAt fast base s p → rights.readable p
  writeBorrow : ∀ p, (callerScope fast base s).exclusive p → rights.writable p
  executeCode : ∀ p, linkedCode fast base p → rights.executable p

theorem caller_code_borrowed {fast : Bool} {base : Val} {s : Cpu} {rights : Authority}
    (resources : CallerResources fast base rights s) (i : CompleteImage fast)
    (offset : Nat) (bound : offset < byteLength ((completeFamily fast base).bytes i)) :
    linkedCode fast base ((completeFamily fast base).address i + BitVec.ofNat 64 offset) :=
  ⟨i, caller_region_contains_offset (imageRegion fast base i) (resources.image.codeValid i) offset bound⟩

theorem caller_code_authority {fast : Bool} {base : Val} {s : Cpu} {rights : Authority}
    (resources : CallerResources fast base rights s) (i : CompleteImage fast) :
    Crypto.BlsG1Neg.X86_64.CodeAuthority ((completeFamily fast base).bytes i)
      ((completeFamily fast base).address i) (callerAuthority fast base s rights) := by
  constructor
  · intro offset bound
    have code := caller_code_borrowed resources i offset bound
    exact ⟨resources.canonicalBorrow _ (Or.inl (Or.inr (Or.inr (Or.inl code)))),
      resources.executeCode _ code, code⟩
  · intro p exec write
    exact resources.separate p write.2 (Or.inr (Or.inr (Or.inl exec.2)))

end Crypto.BlsG1Uncompress.X86_64
