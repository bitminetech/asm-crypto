import Proofs.BlsFpFromBytes64.X86Zero
import Proofs.BlsFpMul.X86Replay
import Proofs.BlsFpAdd.X86Equal
import Proofs.X86_64.FieldReplay
import Proofs.BlsFpNeg.ARM64Serial
import Proofs.BlsFpMul.Montgomery

namespace Crypto.BlsFpFromBytes64.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)

inductive Image where
  | wrapper
  | mul
  | add

def Image.decoder : Image → Array UInt8 → Option Instr
  | .wrapper => Crypto.X25519.Add.X86_64.decodeChunk
  | .mul => Crypto.Kzg.FrMul.X86_64.decodeChunk
  | .add => Crypto.P256.ModAdd.X86_64.decodeChunk

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => x86Instructions
  | .mul => BlsFpMul.x86Instructions
  | .add => BlsFpAdd.x86Instructions

def Image.address (base : Val) : Image → Val
  | .wrapper => base
  | .mul => base + BitVec.ofInt 64 x86MulDelta
  | .add => base + BitVec.ofInt 64 x86AddDelta

def imageRegion (base : Val) (image : Image) : Region := ⟨image.address base, byteLength image.bytes⟩

inductive Table where
  | mulModulus
  | addModulus
  | radixSquared
  | radixCubed

def tableRegion (base : Val) : Table → Region
  | .mulModulus => ⟨Image.mul.address base + BitVec.ofNat 64 Crypto.BlsFpMul.x86ModulusOffset, 56⟩
  | .addModulus => ⟨Image.add.address base + BitVec.ofNat 64 Crypto.BlsFpAdd.x86ModulusOffset, 48⟩
  | .radixSquared => ⟨base + BitVec.ofInt 64 x86RadixSquaredDelta, 48⟩
  | .radixCubed => ⟨base + BitVec.ofInt 64 x86RadixCubedDelta, 48⟩

def input (s : Cpu) : Region := ⟨s.regs.get .rsi, 64⟩
def output (s : Cpu) : Region := ⟨s.regs.get .rdi, 48⟩
def stack (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 264
def link (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def localArea (s : Cpu) : Region := regionSlice (stack s) 64 144
def saved (s : Cpu) : Region := regionSlice (stack s) 216 48

def scopeAt (base : Val) (s : Cpu) : BorrowScope where
  shared p := (∃ image, (imageRegion base image).Contains p) ∨
    (∃ table, (tableRegion base table).Contains p) ∨ (link s).Contains p ∨ (input s).Contains p
  exclusive p := (output s).Contains p ∨ (stack s).Contains p

abbrev CanRead (r : Region) (a : Authority) := ∀ p, r.Contains p → canonical p = true ∧ a.readable p
abbrev CanWrite (r : Region) (a : Authority) := ∀ p, r.Contains p → canonical p = true ∧ a.writable p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  loaded : ∀ (i : Image), loaded i.bytes (i.address base) cpu
  codeAuthority : ∀ (i : Image), CodeAuthority i.bytes (i.address base) authority
  permissions : ScopedAuthority (scopeAt base cpu) authority
  inputValid : (input cpu).Valid
  outputValid : (output cpu).Valid
  stackValid : (stack cpu).Valid
  linkValid : (link cpu).Valid
  codeValid : ∀ i, (imageRegion base i).Valid
  tableValid : ∀ t, (tableRegion base t).Valid
  stackInput : (stack cpu).Disjoint (input cpu)
  stackOutput : (stack cpu).Disjoint (output cpu)
  stackLink : (stack cpu).Disjoint (link cpu)
  stackCode : ∀ i, (stack cpu).Disjoint (imageRegion base i)
  stackTable : ∀ t, (stack cpu).Disjoint (tableRegion base t)
  outputInput : (output cpu).Disjoint (input cpu)
  outputLink : (output cpu).Disjoint (link cpu)
  outputCode : ∀ i, (output cpu).Disjoint (imageRegion base i)
  outputTable : ∀ t, (output cpu).Disjoint (tableRegion base t)
  readInput : CanRead (input cpu) authority
  readOutput : CanRead (output cpu) authority
  readLink : CanRead (link cpu) authority
  readStack : CanRead (stack cpu) authority
  readTable : ∀ t, CanRead (tableRegion base t) authority
  writeOutput : CanWrite (output cpu) authority
  writeStack : CanWrite (stack cpu) authority
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  outputAligned : (output cpu).base.toNat % 8 = 0
  returnCanonical : canonical (cpu.mem.readSize .q (link cpu).base) = true
  mulModulus : readWords (byteView cpu.mem) (tableRegion base .mulModulus).base = Crypto.BlsFpNeg.modulusWords
  mulInverse : cpu.mem.readSize .q ((tableRegion base .mulModulus).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  addModulus : readWords (byteView cpu.mem) (tableRegion base .addModulus).base = Crypto.BlsFpNeg.modulusWords
  squaredValue : (readWords (byteView cpu.mem) (tableRegion base .radixSquared).base).value = radixSquared
  cubedValue : (readWords (byteView cpu.mem) (tableRegion base .radixCubed).base).value = radixCubed

end Crypto.BlsFpFromBytes64.X86_64
