import Proofs.AES128GHASH.X86.Body
import Proofs.AES128GHASH.X86.IO
import Proofs.AES128GHASH.X86.Fragments

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline
open Crypto.X86_64 (platformState)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Keccak256 (byteLength)

def yRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 16⟩
def hRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 16⟩
def inputRegion (s : Cpu) : Region := ⟨s.regs.get .rdx, (count s).toNat⟩
def frameRegion (s : Cpu) : Region := Crypto.HMACSHA256.stackRegion (s.regs.get .rsp) 72
def linkRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def imageRegion (base : Val) : Region := ⟨base, byteLength imageBytes⟩

def callScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (hRegion s).Contains p ∨ (inputRegion s).Contains p ∨
    (linkRegion s).Contains p ∨ (imageRegion base).Contains p
  exclusive p := (yRegion s).Contains p ∨ (frameRegion s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  entry : cpu.rip = base
  live : cpu.ms = none
  direction : cpu.flags.df = false
  loaded : loaded base cpu
  code : CodeAuthority imageBytes base authority
  scope : ScopedAuthority (callScope base cpu) authority
  stackSpace : 72 ≤ (cpu.regs.get .rsp).toNat
  stackAlign : (cpu.regs.get .rsp).toNat % 16 = 8
  stateValid : (yRegion cpu).Valid
  keyValid : (hRegion cpu).Valid
  sourceValid : (inputRegion cpu).Valid
  linkValid : (linkRegion cpu).Valid
  linkCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  stateFrame : (yRegion cpu).Disjoint (frameRegion cpu)
  separate : ∀ p, (callScope base cpu).exclusive p → ¬ (callScope base cpu).shared p
  stateRead : ∀ p, (yRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  stateWrite : ∀ p, (yRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  keyRead : ∀ p, (hRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  sourceRead : ∀ p, (inputRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  frameRead : ∀ p, (frameRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  frameWrite : ∀ p, (frameRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  linkRead : ∀ p, (linkRegion cpu).Contains p → canonical p = true ∧ authority.readable p

theorem Invocation.targets {base : Val} (call : Invocation base) : TargetAddresses base :=
  ⟨(call.code.code 0x2b (by decide +kernel)).1, (call.code.code 0x87 (by decide +kernel)).1,
    (call.code.code 0x5b (by decide +kernel)).1, (call.code.code 0xd8 (by decide +kernel)).1⟩

def Invocation.reference {base : Val} (call : Invocation base) : Block :=
  ethUpdate (limbsAt call.cpu.mem (yRegion call.cpu).base).pack
    (limbsAt call.cpu.mem (hRegion call.cpu).base).pack
    (message call.cpu.mem (inputRegion call.cpu).base (inputRegion call.cpu).bytes)

structure Result {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  output : (limbsAt out.mem (yRegion call.cpu).base).pack = call.reference
  live : out.ms = none
  returnPc : out.rip = call.cpu.mem.readSize .q (linkRegion call.cpu).base
  rsp : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = call.cpu.regs.get (Crypto.X86_64.savedReg i)
  platform : platformState out = platformState call.cpu
  frame : ∀ p, (callScope base call.cpu).protected p → ¬ (yRegion call.cpu).Contains p →
    ¬ (frameRegion call.cpu).Contains p → out.mem.read p = call.cpu.mem.read p

end AES128GHASH.X86_64
