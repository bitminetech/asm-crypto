import Proofs.BlsSecretKey.X86Replay

namespace Crypto.BlsSecretKey.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrFromBytes.X86_64 (CodeAuthority)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

def codeRegion (base : Val) : Region := ⟨base, byteLength instructions⟩
def keyRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def resultRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 32⟩
def tableRegion (base : Val) : Region := ⟨poolAddress base, 32⟩
def linkRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (keyRegion s).Contains p ∨ (tableRegion base).Contains p ∨
    (linkRegion s).Contains p
  exclusive p := (resultRegion s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  entry : cpu.rip = base
  live : cpu.ms = none
  image : loaded instructions base cpu
  codeExtent : (codeRegion base).Valid
  inputExtent : (keyRegion cpu).Valid
  outputExtent : (resultRegion cpu).Valid
  tableExtent : (tableRegion base).Valid
  returnExtent : (linkRegion cpu).Valid
  stackAligned : (linkRegion cpu).base.toNat % 16 = 8
  outputCode : (resultRegion cpu).Disjoint (codeRegion base)
  outputKey : (resultRegion cpu).Disjoint (keyRegion cpu)
  outputTable : (resultRegion cpu).Disjoint (tableRegion base)
  outputLink : (resultRegion cpu).Disjoint (linkRegion cpu)
  executable : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  input : ∀ p, (keyRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  constants : ∀ p, (tableRegion base).Contains p → canonical p = true ∧ authority.readable p
  writable : ∀ p, (resultRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  returnRead : ∀ p, (linkRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  returnCanonical : canonical (cpu.mem.readSize .q (linkRegion cpu).base) = true
  readOnlyImage : ∀ p, authority.executable p → ¬authority.writable p
  modulus : poolWords cpu base = modulusWords
  permissions : ScopedAuthority (scope base cpu) authority

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (scope base c.cpu)

theorem Invocation.code_grants {base : Val} (c : Invocation base) : CodeAuthority instructions base c.authority :=
  ⟨fun j inside => c.executable _ (caller_region_contains_offset _ c.codeExtent j inside), c.readOnlyImage⟩

theorem Invocation.target {base : Val} (c : Invocation base) : canonical (c.cpu.rip + 0x69#64) = true := by
  rw [c.entry]
  exact (c.code_grants.code 105 (by decide +kernel)).1

theorem Invocation.keeps_link {base : Val} (c : Invocation base) : HoldsReturn c.cpu := by
  intro i
  have limit := caller_outside_delta _ c.outputExtent
    ((linkRegion c.cpu).base + BitVec.ofNat 64 i.val) (by
      intro held
      exact c.outputLink _ ⟨held, caller_region_contains_offset _ c.returnExtent i.val i.isLt⟩)
  exact Nat.not_lt.mpr limit

def Invocation.key {base : Val} (c : Invocation base) : KeyBytes :=
  digestAt (byteView c.cpu.mem) (c.cpu.regs.get .rdi)

def Invocation.accepted {base : Val} (c : Invocation base) : Bool := (reference c.key).isSome

theorem Invocation.accepted_correct {base : Val} (c : Invocation base) :
    c.accepted = true ↔ validKey c.cpu := by
  unfold Invocation.accepted
  rw [reference_eq]
  change (if validKey c.cpu then some (EthLib.Base.ByteOrder.toLE 32 (keyValue c.key)) else none).isSome = true ↔ _
  by_cases h : validKey c.cpu <;> simp [h]

structure SamePublic {base : Val} (a b : Invocation base) : Prop where
  source : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
  output : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)
  acceptance : validKey a.cpu ↔ validKey b.cpu

end Crypto.BlsSecretKey.X86_64
