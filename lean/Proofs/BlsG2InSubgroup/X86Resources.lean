import Proofs.BlsG2InSubgroup.X86Entry
import Proofs.BlsG2InSubgroup.X86Tables

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2InSubgroup.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace callAt called)
open Crypto.BlsG2InSubgroupImage
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (DataGrants CodeAuthority)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)


open Crypto.X86_64 (Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.BlsG2Double.X86_64 (hasADX)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.BlsG2Double (pointRegion pointValue readPoint decode)
open Crypto.BlsG2Mul (Canonical Holds)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Keccak256 (byteLength)
variable [FeatureProfile]
variable {base : Val} {a b : Authority} {s t u : Cpu} {e f : Trace} {wide : BorrowScope}

open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
variable {k : Callee}

open Crypto.BlsG2Mul.Standard.X86_64 (CanRead CanWrite)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)

def flagRegion (s : Cpu) : Region := ⟨s.regs.get .rsi,8⟩
def stack (s : Cpu) := stackRegion (s.regs.get .rsp) 4088
def childLink (s : Cpu) := slice (stack s) 3160 8
def slot (s : Cpu) (i : Slot) := pointRegion (loc s i)
def inputPoint (s : Cpu) := decode (readPoint (byteView s.mem) (loc s .input))
def image (base : Val) : Region := ⟨base,byteLength instructions⟩

def scopeAt (base : Val) (s : Cpu) : BorrowScope where
  shared p := (image base).Contains p ∨
    (∃ k t, t.rip = target base k ∧ subgroupStatic (target base k) t p k) ∨
    (entryLink s).Contains p ∨ (slot s .input).Contains p
  exclusive p := (stack s).Contains p ∨ (flagRegion s).Contains p

structure Resources (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  aligned : (cpu.regs.get .rsp).toNat % 16 = 8
  layout : Buffers (cpu.regs.get .rdi) (activeStack cpu + 288#64) (activeStack cpu)
  available : 4088 ≤ (cpu.regs.get .rsp).toNat
  flagValid : (flagRegion cpu).Valid
  flagAligned : (cpu.regs.get .rsi).toNat % 8 = 0
  flagApart : (stack cpu).Disjoint (flagRegion cpu)
  inStack : ∀ i, i ≠ .input → ∀ p, (slot cpu i).Contains p → (stack cpu).Contains p
  childApart : ∀ k i, (slice (stack cpu) (3160 - usage k) (usage k)).Disjoint (slot cpu i)
  linkApart : ∀ i, (childLink cpu).Disjoint (slot cpu i)
  savedApart : ∀ i, (entrySaved cpu).Disjoint (slot cpu i)
  linkValid : (entryLink cpu).Valid
  returnCanonical : canonical (link cpu) = true
  targets : ∀ k, canonical (target base k) = true
  links : ∀ n : Site, canonical (atIndex base (n.val+1)) = true
  code : loaded instructions base cpu
  codeValid : (image base).Valid
  executeCode : ∀ i < byteLength instructions,
    canonical (base+BitVec.ofNat 64 i) = true ∧ authority.executable (base+BitVec.ofNat 64 i)
  separate : ∀ p, (scopeAt base cpu).exclusive p → ¬(scopeAt base cpu).shared p
  tables : ∀ k (s : Cpu), s.rip = target base k →
    (∀ p, subgroupStatic (target base k) s p k → s.mem.read p = cpu.mem.read p) →
    Tables (target base k) s authority k
  reads : ∀ i, CanRead (slot cpu i) authority
  readStack : CanRead (stack cpu) authority
  readLink : CanRead (entryLink cpu) authority
  writes : ∀ p, (scopeAt base cpu).exclusive p → canonical p = true ∧ authority.writable p
  canonicalInput : Canonical (byteView cpu.mem) (loc cpu .input)

variable {c : Resources base}

def Resources.clip (c : Resources base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (scopeAt base c.cpu).protected p,
    fun p => c.authority.writable p ∧ (scopeAt base c.cpu).exclusive p,
    fun p => c.authority.executable p ∧ (image base).Contains p⟩

theorem Resources.codeHeld (c : Resources base) (j : Nat) (fit : j < byteLength instructions) :
    (scopeAt base c.cpu).protected (base + BitVec.ofNat 64 j) :=
  .inl (.inl (caller_region_contains_offset _ c.codeValid j fit))

theorem Resources.access (c : Resources base) : CodeAuthority instructions base c.clip :=
  ⟨fun i fit => ⟨(c.executeCode i fit).1,(c.executeCode i fit).2,
    caller_region_contains_offset _ c.codeValid i fit⟩,
    fun p ex wr => c.separate p wr.2 (.inl ex.2)⟩

theorem Resources.walk (c : Resources base) (run : LinkedReplay (family base) c.clip s e t) :
    Walk base c.authority (scopeAt base c.cpu) s e t :=
  Walk.wrapper (b := c.clip) ⟨fun _ h => h.1,fun _ h => h.1,fun _ h => h.1⟩
    ⟨fun _ h => h.2,fun _ h => h.2,fun _ h => .inl (.inl h.2)⟩ c.codeHeld run

theorem Resources.stack_valid (c : Resources base) : (stack c.cpu).Valid :=
  stackRegion_valid _ _ c.available

theorem Resources.workGrant (c : Resources base) {i : Slot} (x : i ≠ .input) {p : Val}
    (a : (slot c.cpu i).Contains p) : (scopeAt base c.cpu).exclusive p :=
  .inl (c.inStack i x p a)

theorem Resources.held (c : Resources base) (i : Slot) (p : Val) (a : (slot c.cpu i).Contains p) :
    (scopeAt base c.cpu).protected p := by
  by_cases x : i = .input
  · subst i;exact .inl (.inr (.inr (.inr a)))
  · exact .inr (c.workGrant x (a))

structure Stable (c : Resources base) (s : Cpu) : Prop where
  live : s.ms = none
  outside : ∀ p, ¬(scopeAt base c.cpu).exclusive p → s.mem.read p = c.cpu.mem.read p

theorem Stable.code (h : Stable c s) : loaded instructions base s := by
  intro i hi
  have hit := caller_region_contains_offset _ c.codeValid i hi
  exact (congrArg UInt8.ofBitVec (h.outside _ (fun e => c.separate _ e (.inl hit)))).trans (c.code i hi)

#print axioms Resources.walk
end Crypto.BlsG2InSubgroup.X86_64
