import Proofs.Secp256k1ModPow.X86Rounds
import Proofs.Secp256k1ModPow.X86ProductReplay

namespace Crypto.Secp256k1.ModPow.X86_64

open Crypto.P256.ModPow (encodeMont)
open X86
open Crypto.Baseline (Authority Region BorrowScope)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.X86_64 (DataByte Environment)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.P256.ModMul (Modulus)
open Crypto.P256.ModMul.X86_64 (readLimbs)

def stack (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 208
def returnSlot (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def destination (s : Cpu) : Region := ⟨s.regs.get .rcx, 32⟩
def input (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def exponentInput (s : Cpu) : Region := ⟨s.regs.get .rsi, 32⟩
def constants (s : Cpu) : Region := ⟨s.regs.get .rdx, 104⟩
def codeRegion (base : Val) : Region := ⟨base, byteLength instructions⟩
def childCodeRegion (base : Val) : Region := Crypto.Ed25519.ScalarMul.X86_64.codeRegion (base + BitVec.ofNat 64 multiplierOffset)

def scopeAt (base : Val) (s : Cpu) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (childCodeRegion base).Contains p ∨ (returnSlot s).Contains p ∨
    ((input s).Contains p ∨ (exponentInput s).Contains p ∨ (constants s).Contains p)
  exclusive p := (stack s).Contains p ∨ (destination s).Contains p

structure Readable (r : Region) (a : Authority) : Prop where
  extent : r.Valid
  read : ∀ p, r.Contains p → canonical p = true ∧ a.readable p

structure Writable (r : Region) (a : Authority) : Prop where
  extent : r.Valid
  write : ∀ p, r.Contains p → canonical p = true ∧ a.writable p

abbrev initialModulus (s : Cpu) := (readLimbs s.mem (constants s).base).value
abbrev initialBase (s : Cpu) := (readLimbs s.mem (input s).base).value
abbrev initialExp (s : Cpu) := (readLimbs s.mem (exponentInput s).base).value
abbrev initialInverse (s : Cpu) := (s.mem.readSize .q ((constants s).base + 32#64)).toNat
abbrev initialOne (s : Cpu) := (readLimbs s.mem ((constants s).base + 40#64)).value

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  code : loaded instructions base cpu
  child : loaded Crypto.Ed25519.ScalarMulImage.X86_64.instructions (base + BitVec.ofNat 64 multiplierOffset) cpu
  codeValid : (codeRegion base).Valid
  childValid : (childCodeRegion base).Valid
  codeAccess : CodeAuthority instructions base authority
  childAccess : CodeAuthority Crypto.Ed25519.ScalarMulImage.X86_64.instructions (base + BitVec.ofNat 64 multiplierOffset) authority
  available : 208 ≤ (cpu.regs.get .rsp).toNat
  stackAlignment : (cpu.regs.get .rsp).toNat % 16 = 8
  source : Readable (input cpu) authority
  exponent : Readable (exponentInput cpu) authority
  config : Readable (constants cpu) authority
  result : Writable (destination cpu) authority
  link : Readable (returnSlot cpu) authority
  frameRead : ∀ p, (stack cpu).Contains p → canonical p = true ∧ authority.readable p
  frameWrite : ∀ p, (stack cpu).Contains p → canonical p = true ∧ authority.writable p
  frameInput : (stack cpu).Disjoint (input cpu)
  frameExponent : (stack cpu).Disjoint (exponentInput cpu)
  frameTable : (stack cpu).Disjoint (constants cpu)
  frameResult : (stack cpu).Disjoint (destination cpu)
  frameLink : (stack cpu).Disjoint (returnSlot cpu)
  resultInput : (destination cpu).Disjoint (input cpu)
  resultExp : (destination cpu).Disjoint (exponentInput cpu)
  resultTable : (destination cpu).Disjoint (constants cpu)
  resultLink : (destination cpu).Disjoint (returnSlot cpu)
  permissions : ScopedAuthority (scopeAt base cpu) authority
  returnCanonical : canonical (cpu.mem.readSize .q (returnSlot cpu).base) = true
  modulo : Modulus (initialModulus cpu) (initialInverse cpu)
  reduced : initialBase cpu < initialModulus cpu
  one : initialOne cpu = encodeMont (initialModulus cpu) 1

def Invocation.Environment {base : Val} (c : Invocation base) : Type := Crypto.X86_64.Environment (scopeAt base c.cpu)

theorem Invocation.stackValid {base : Val} (c : Invocation base) : (stack c.cpu).Valid :=
  stackRegion_valid _ _ c.available

theorem Invocation.round_code {base : Val} (c : Invocation base) : RoundCode base := by
  refine ⟨fun off fits => (c.codeAccess.code off fits).1, ?_⟩
  have byte := c.childAccess.code 0 (by decide +kernel)
  simpa using byte.1

theorem Invocation.code_held {base : Val} (c : Invocation base) (r : Image) (i : Nat)
    (inside : i < byteLength ((familyAt base).bytes r)) :
    (scopeAt base c.cpu).protected ((familyAt base).address r + BitVec.ofNat 64 i) := by
  cases r
  · exact .inl (.inl (caller_region_contains_offset _ c.codeValid i inside))
  · exact .inl (.inr (.inl (caller_region_contains_offset _ c.childValid i inside)))

theorem checked_access {r : Region} {a : Authority} (write : Bool) (extent : r.Valid)
    (rights : ∀ p, r.Contains p → canonical p = true ∧ (if write then a.writable p else a.readable p))
    (off size : Nat) (fits : off + size ≤ r.bytes) :
    DataPermitted a ⟨write, r.base + BitVec.ofNat 64 off, size⟩ := by
  rintro _ ⟨i, within, rfl⟩
  change i < size at within
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact rights _ (caller_region_contains_offset _ extent _ (by omega))

end Crypto.Secp256k1.ModPow.X86_64
