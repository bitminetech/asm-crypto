import Proofs.Ed25519FePow.X86FreshLinked
import Proofs.ARM64.ImportedCallerEntry

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Add.X86_64 (memoryWords)
open EthLib.Base.ByteOrder (ofLE)

def wrapperArea (base : Val) : Region := ⟨base, byteLength instructions⟩
def multiplierArea (base : Val) : Region :=
  ⟨base + BitVec.ofNat 64 multiplierOffset, byteLength childInstructions⟩
def stackArea (s : Cpu) : Region := ⟨s.regs.get .rsp - 232#64, 232⟩
def returnArea (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def inputArea (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def exponentArea (s : Cpu) : Region := ⟨s.regs.get .rsi, 32⟩
def outputArea (s : Cpu) : Region := ⟨s.regs.get .rdx, 32⟩

def borrowScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (wrapperArea base).Contains p ∨ (multiplierArea base).Contains p ∨
    (returnArea s).Contains p ∨ (inputArea s).Contains p ∨ (exponentArea s).Contains p
  exclusive p := (stackArea s).Contains p ∨ (outputArea s).Contains p

def exponentValue (s : Cpu) : Nat := ofLE (memoryWords s (exponentArea s).base).bytes

structure Call (base : Val) where
  cpu : Cpu
  auth : Authority
  entry : cpu.rip = base
  live : cpu.ms = none
  wrapper : loaded instructions base cpu
  wrapperCode : CodeAuthority instructions base auth
  multiplier : loaded childInstructions (multiplierArea base).base cpu
  multiplierCode : CodeAuthority childInstructions (multiplierArea base).base auth
  wrapperValid : (wrapperArea base).Valid
  multiplierValid : (multiplierArea base).Valid
  inputValid : (inputArea cpu).Valid
  exponentValid : (exponentArea cpu).Valid
  outputValid : (outputArea cpu).Valid
  returnValid : (returnArea cpu).Valid
  inputAligned : (inputArea cpu).base.toNat % 8 = 0
  exponentAligned : (exponentArea cpu).base.toNat % 8 = 0
  outputAligned : (outputArea cpu).base.toNat % 8 = 0
  stackFits : 232 ≤ (cpu.regs.get .rsp).toNat
  returnPC : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  codePC : ∀ p, (wrapperArea base).Contains p ∨ (multiplierArea base).Contains p → canonical p = true
  dataPC : ∀ p, (borrowScope base cpu).protected p → canonical p = true
  exponentFits : exponentValue cpu < 2 ^ 255
  stackInput : (stackArea cpu).Disjoint (inputArea cpu)
  stackExponent : (stackArea cpu).Disjoint (exponentArea cpu)
  stackOutput : (stackArea cpu).Disjoint (outputArea cpu)
  stackReturn : (stackArea cpu).Disjoint (returnArea cpu)
  stackCode : (stackArea cpu).Disjoint (wrapperArea base)
  stackMultiplier : (stackArea cpu).Disjoint (multiplierArea base)
  outputInput : (outputArea cpu).Disjoint (inputArea cpu)
  outputExponent : (outputArea cpu).Disjoint (exponentArea cpu)
  outputReturn : (outputArea cpu).Disjoint (returnArea cpu)
  outputCode : (outputArea cpu).Disjoint (wrapperArea base)
  outputMultiplier : (outputArea cpu).Disjoint (multiplierArea base)
  stackRead : ∀ p, (stackArea cpu).Contains p → auth.readable p
  stackWrite : ∀ p, (stackArea cpu).Contains p → auth.writable p
  returnRead : ∀ p, (returnArea cpu).Contains p → auth.readable p
  inputRead : ∀ p, (inputArea cpu).Contains p → auth.readable p
  exponentRead : ∀ p, (exponentArea cpu).Contains p → auth.readable p
  outputWrite : ∀ p, (outputArea cpu).Contains p → auth.writable p
  permissions : ScopedAuthority (borrowScope base cpu) auth

structure SameCallerPublic {base : Val} (a b : Call base) : Prop where
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  source : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
  exponentAddress : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi
  destination : a.cpu.regs.get .rdx = b.cpu.regs.get .rdx
  returnAddress : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)
  exponent : exponentValue a.cpu = exponentValue b.cpu

theorem Call.stackValid {base : Val} (c : Call base) : (stackArea c.cpu).Valid := by
  have fits : 232#64 ≤ c.cpu.regs.get .rsp := c.stackFits
  change (c.cpu.regs.get .rsp - 232#64).toNat + 232 ≤ 2 ^ 64
  rw [BitVec.toNat_sub_of_le fits]
  change (c.cpu.regs.get .rsp).toNat - 232 + 232 ≤ 2 ^ 64
  have upper := (c.cpu.regs.get .rsp).isLt
  change 232 ≤ (c.cpu.regs.get .rsp).toNat at fits
  omega

theorem Call.stackByte {base : Val} (c : Call base) (off : Nat) (fits : off < 232) :
    (stackArea c.cpu).Contains ((stackArea c.cpu).base + BitVec.ofNat 64 off) :=
  caller_region_contains_offset _ c.stackValid _ fits

theorem Call.wrapCanonical {base : Val} (c : Call base) (off : Nat) (fits : off < byteLength instructions) :
    canonical (base + BitVec.ofNat 64 off) = true :=
  c.codePC _ (.inl (caller_region_contains_offset _ c.wrapperValid _ fits))

theorem Call.childCanonical {base : Val} (c : Call base) : canonical (multiplierArea base).base = true := by
  have present : (multiplierArea base).Contains ((multiplierArea base).base + BitVec.ofNat 64 0) :=
    caller_region_contains_offset _ c.multiplierValid _ (by change 0 < byteLength childInstructions; decide +kernel)
  exact c.codePC _ (.inr (by simpa using present))

def localStack (s : Cpu) : Val := (stackArea s).base + 80#64

theorem localStack_sub (s : Cpu) : localStack s = s.regs.get .rsp - 152#64 := by
  unfold localStack stackArea
  bv_omega

theorem Call.stackData {base : Val} (c : Call base) (write : Bool) (off n : Nat)
    (fits : off + n ≤ 232) :
    Crypto.Poly1305.X86_64.DataPermitted c.auth
      ⟨write, (stackArea c.cpu).base + BitVec.ofNat 64 off, n⟩ := by
  intro p seen
  obtain ⟨i, within, rfl⟩ := seen
  change i < n at within
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  have there := c.stackByte (off + i) (by omega)
  refine ⟨c.dataPC _ (.inr (.inl there)), ?_⟩
  cases write
  · exact c.stackRead _ there
  · exact c.stackWrite _ there

end Crypto.Ed25519.FePow.X86_64
