import Proofs.BlsFp12Frobenius.X86Addresses
import Proofs.BlsFp6Mul.X86Multiply
import Proofs.BlsFpNeg.X86Equal

namespace Crypto.BlsFp12Frobenius.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp12Mul (whole)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)

def stack (s : Cpu) : Region := ⟨s.regs.get .rsp - 472#64, 472⟩
def link (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def child (s : Cpu) : Region := slice (stack s) 0 320
def temporary (s : Cpu) : Region := slice (stack s) 320 96
def spill (s : Cpu) : Region := slice (stack s) 424 48

def negateSite (base : Val) := base + BitVec.ofInt 64 x86NegateDelta
def multiplySite (base : Val) := base + BitVec.ofInt 64 x86MultiplyDelta

inductive Image where
  | wrapper | negate | multiply (image : BlsFp2Mul.X86_64.Image)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => x86Instructions
  | .negate => BlsFpNeg.x86Instructions
  | .multiply image => image.bytes

def Image.base (base : Val) : Image → Val
  | .wrapper => base
  | .negate => negateSite base
  | .multiply image => image.address { (default : Cpu) with rip := multiplySite base }

def Image.region (base : Val) (i : Image) : Region := ⟨i.base base, byteLength i.bytes⟩

inductive Table where
  | powers | positions | pool
  deriving DecidableEq

def Table.region (base : Val) : Table → Region
  | .powers => ⟨X86_64.powers base, 576⟩
  | .positions => ⟨X86_64.positions base, 24⟩
  | .pool => ⟨multiplySite base + 58848#64, 56⟩

def parameters (base : Val) (s : Cpu) : BorrowScope where
  shared p := (∃ image : Image, (image.region base).Contains p) ∨
    (∃ t : Table, (t.region base).Contains p) ∨ (link s).Contains p ∨
    ((whole (input s)).Contains p ∧ ¬(whole (output s)).Contains p)
  exclusive p := (whole (output s)).Contains p ∨ (stack s).Contains p

abbrev Read := BlsFp6Mul.X86_64.Read
abbrev Write := BlsFp6Mul.X86_64.Write

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  placed : ∀ image : Image, loaded image.bytes (image.base base) cpu
  executeImage : ∀ image : Image, CodeAuthority image.bytes (image.base base) authority
  permissions : ScopedAuthority (parameters base cpu) authority
  wx : ∀ p, authority.executable p → ¬authority.writable p
  codeValid : ∀ image : Image, (image.region base).Valid
  tableValid : ∀ t : Table, (t.region base).Valid
  outputValid : (whole (output cpu)).Valid
  inputValid : (whole (input cpu)).Valid
  stackValid : (stack cpu).Valid
  linkValid : (link cpu).Valid
  stackCode : ∀ image : Image, (stack cpu).Disjoint (image.region base)
  stackInput : (stack cpu).Disjoint (whole (input cpu))
  stackOutput : (stack cpu).Disjoint (whole (output cpu))
  stackLink : (stack cpu).Disjoint (link cpu)
  stackTable : ∀ t : Table, (stack cpu).Disjoint (t.region base)
  outputCode : ∀ image : Image, (whole (output cpu)).Disjoint (image.region base)
  outputLink : (whole (output cpu)).Disjoint (link cpu)
  outputTable : ∀ t : Table, (whole (output cpu)).Disjoint (t.region base)
  placement : output cpu = input cpu ∨ (whole (output cpu)).Disjoint (whole (input cpu))
  inputRead : Read (whole (input cpu)) authority
  stackRead : Read (stack cpu) authority
  stackWrite : Write (stack cpu) authority
  linkRead : Read (link cpu) authority
  tableRead : ∀ t : Table, Read (t.region base) authority
  outputWrite : Write (whole (output cpu)) authority
  reduced : ∀ i : Fin 6, (readFp2 (byteView cpu.mem) (laneAddr (input cpu) i)).canonical
  powersValue : ∀ i : Fin 6, readFp2 (byteView cpu.mem) (laneAddr (powers base) i) = table i
  offsets : ∀ i : Fin 6, IndexContents base cpu i
  modulus : readWords (byteView cpu.mem) (Table.region base .pool).base = modulusWords
  inverse : cpu.mem.readSize .q ((Table.region base .pool).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  inputAligned : (input cpu).toNat % 8 = 0
  outputAligned : (output cpu).toNat % 8 = 0
  powersAligned : (powers base).toNat % 8 = 0
  initialReturn : canonical (cpu.mem.readSize .q (link cpu).base) = true
  negReturn : canonical (base + 159#64) = true
  mulReturn : canonical (base + 179#64) = true

end Crypto.BlsFp12Frobenius.X86_64
