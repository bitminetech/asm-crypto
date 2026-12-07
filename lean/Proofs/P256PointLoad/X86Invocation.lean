import Proofs.P256PointLoad.X86Native
import Proofs.P256PointLoad.Constants

namespace Crypto.P256.PointLoad.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

def inputAt (s : Cpu) : Region := ⟨s.regs.get .rdi, 65⟩
def outputAt (s : Cpu) : Region := ⟨s.regs.get .rsi, 96⟩
def stackAt (s : Cpu) : Region := ⟨s.regs.get .rsp - 240#64, 240⟩
def returnAt (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def tableAt (base : Val) : Region := ⟨base + 0x1618#64, 304⟩

def Image.region (base : Val) (r : Image) : Region := ⟨r.address base, byteLength r.bytes⟩

def borrowScope (base : Val) (s : Cpu) : BorrowScope where
  shared p :=
    (∃ image : Image, (image.region base).Contains p) ∨
      (tableAt base).Contains p ∨ (inputAt s).Contains p ∨ (returnAt s).Contains p
  exclusive p := (outputAt s).Contains p ∨ (stackAt s).Contains p

structure Readable (a : Authority) (r : Region) : Prop where
  valid : r.Valid
  grant : ∀ p, r.Contains p → canonical p = true ∧ a.readable p

structure Writable (a : Authority) (r : Region) : Prop where
  valid : r.Valid
  grant : ∀ p, r.Contains p → canonical p = true ∧ a.writable p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  entry : cpu.rip = base
  live : cpu.ms = none
  code : ∀ r : Image, loaded r.bytes (r.address base) cpu
  executable : ∀ r : Image, CodeAuthority r.bytes (r.address base) authority
  codeValid : ∀ r : Image, (r.region base).Valid
  stackAvailable : 240 ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  inputAligned : (inputAt cpu).base.toNat % 8 = 0
  outputAligned : (outputAt cpu).base.toNat % 8 = 0
  tableAligned : (tableAt base).base.toNat % 8 = 0
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  stackOutput : (stackAt cpu).Disjoint (outputAt cpu)
  separated : ∀ p, (borrowScope base cpu).exclusive p → ¬(borrowScope base cpu).shared p
  permissions : ScopedAuthority (borrowScope base cpu) authority
  readInput : Readable authority (inputAt cpu)
  readOutput : Readable authority (outputAt cpu)
  readStack : Readable authority (stackAt cpu)
  readReturn : Readable authority (returnAt cpu)
  readConstants : Readable authority (tableAt base)
  writeOutput : Writable authority (outputAt cpu)
  writeStack : Writable authority (stackAt cpu)
  prime : readLimbs cpu.mem (tableAt base).base = primeWords
  inverse : cpu.mem.readSize .q ((tableAt base).base + 32#64) = 1#64
  one : readLimbs cpu.mem ((tableAt base).base + 40#64) = oneWords
  encoding : readLimbs cpu.mem ((tableAt base).base + 72#64) = encodingWords
  coefficient : readLimbs cpu.mem ((tableAt base).base + 272#64) = coefficientWords

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (borrowScope base c.cpu)

theorem image_held {base : Val} (c : Invocation base) (r : Image) (off : Nat) (valid : off < byteLength r.bytes) :
    (borrowScope base c.cpu).protected (r.address base + BitVec.ofNat 64 off) :=
  .inl (.inl ⟨r, caller_region_contains_offset (r.region base) (c.codeValid r) off valid⟩)

end Crypto.P256.PointLoad.X86_64
