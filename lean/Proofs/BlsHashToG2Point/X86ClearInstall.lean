import Proofs.BlsHashToG2Point.X86Install
import Proofs.BlsHashToG2Point.X86ClearSetup

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

namespace Clear

open Crypto.BlsClearCofactor.X86_64
open Crypto.BlsClearCofactor (Slot Buffers locations Site Callee)
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace callAt called)
open Crypto.BlsClearCofactorImage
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
open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.BlsG2Mul.Standard.X86_64 (CanRead CanWrite)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)

structure Placement (l : Layout) (base : BitVec 64) (auth : Authority) (s : Cpu) : Prop where
  apart : ∀ p, (stack s).Contains p ∨ l.buffer p →
    ¬ ((image base).Contains p ∨ (∃ k t, t.rip = target base k ∧ cofactorStatic (target base k) t p k) ∨ (entryLink s).Contains p)
  linkValid : (entryLink s).Valid
  targets : ∀ k, canonical (target base k) = true
  links : ∀ n : Site, canonical (atIndex base (n.val+1)) = true
  code : loaded instructions base s
  codeValid : (image base).Valid
  executeCode : ∀ i < byteLength instructions,
    canonical (base+BitVec.ofNat 64 i) = true ∧ auth.executable (base+BitVec.ofNat 64 i)
  tables : ∀ k (t : Cpu), t.rip = target base k →
    (∀ p, cofactorStatic (target base k) t p k → t.mem.read p = s.mem.read p) →
    Tables (target base k) t auth k
  readLink : CanRead (entryLink s) auth

variable {l : Layout} {base : BitVec 64} {auth : Authority} {s : Cpu}

theorem clear (h : Entry l base auth s) (p : Placement l base auth s)
    (op : Phase.Operands l (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx) .clear)
    (data : Phase.Input l (byteView s.mem) .clear)
    : ClearCall.Setup l base auth s := by
  unfold Phase.Operands at op
  exact {
    room := h.room.narrow (by decide : 2744 ≤ 2744)
    src := op.1
    temp := op.2.1
    dst := op.2.2
    data := data
    bufferRead := h.bufferRead
    bufferWrite := h.bufferWrite
    stackWrite := fun p hit => h.stackWrite p (h.room.sub (by decide : 2744 ≤ 2744) hit)
    apart := p.apart
    pc := h.pc
    live := h.live
    aligned := h.aligned
    linkValid := p.linkValid
    returnCanonical := h.link
    targets := p.targets
    links := p.links
    code := p.code
    codeValid := p.codeValid
    executeCode := p.executeCode
    tables := p.tables
    readStack := fun p hit => h.stackRead p (h.room.sub (by decide : 2744 ≤ 2744) hit)
    readLink := p.readLink
  }

end Clear

#print axioms Clear.clear

end Crypto.BlsHashToG2Point.X86_64.Stages
