import Proofs.KzgComputeBlobKzgProof.X86Invocation
import Proofs.KzgComputeBlobKzgProof.Storage
import Proofs.KzgProofImpl.X86Equal

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open EthLib.Cryptography.Kzg (TrustedSetup)
open X86 (Cpu Val)

variable {rom : Region → Prop} {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat} {c : Invocation rom profile base s size}

structure OpeningArgs (base : Val) (s u : Cpu) (size : Nat) : Prop where
  pc : u.rip = openingBase base
  setup : u.regs.get .rdi = (buffers s size).settings
  poly : u.regs.get .rsi = (buffers s size).poly.base
  scalar : u.regs.get .rdx = (buffers s size).scalar.base
  arena : u.regs.get .rcx = (buffers s size).arena.base
  point : u.regs.get .r8 = (buffers s size).point.base
  value : u.regs.get .r9 = (buffers s size).value.base

variable (h : AtCall c u) (a : OpeningArgs base s u size)

include a in
theorem opening_request : Crypto.Kzg.ProofImpl.X86_64.request u = (buffers s size).opening := by
  unfold Crypto.Kzg.ProofImpl.X86_64.request
  rw [a.setup,a.poly,a.scalar,a.arena,a.point,a.value]
  rfl

include h in
theorem opening_inside : ∀ p, (Crypto.Kzg.ProofImpl.X86_64.layoutAt u).area.Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.regs.get .rsp) 1544).Contains p → _
  rw [h.stack]
  exact stack_child (used := 64) c.enough (by decide)

include h in
theorem opening_separate : (Crypto.Kzg.ProofImpl.X86_64.layoutAt u).area.Disjoint (localFrame s) := by
  change (stackRegion (u.regs.get .rsp) 1544).Disjoint _
  rw [h.stack]
  exact stack_separate (used := 64) c.enough (by decide)

include h a in
theorem opening_layout : Crypto.Kzg.ProofImpl.Layout (Crypto.Kzg.ProofImpl.X86_64.request u) (Crypto.Kzg.ProofImpl.X86_64.layoutAt u) := by
  rw [opening_request a]
  refine ⟨h.ready.opening_valid,h.ready.opening_aligned,Crypto.Kzg.ProofImpl.X86_64.stack_good u (by have := h.room;omega),?_,?_⟩
  · change ((u.regs.get .rsp) - 56#64).toNat % 16 = 0
    have room := h.room
    have align := h.align
    rw [BitVec.toNat_sub_of_le (by change 56 ≤ (u.regs.get .rsp).toNat;omega)]
    change ((u.regs.get .rsp).toNat - 56) % 16 = 0
    omega
  · intro p hit st
    rcases h.ready.opening_live p hit with setup | work
    · exact c.mapping.stackSetup p ⟨opening_inside h p st,setup⟩
    · exact c.mapping.stackStorage p ⟨opening_inside h p st,work⟩

def openingOwned (u : Cpu) (p : Address) :=
  (Crypto.Kzg.ProofImpl.X86_64.layoutAt u).area.Contains p ∨ (Crypto.Kzg.ProofImpl.X86_64.request u).writable p

def openingROM (c : Invocation rom profile base s size) (u : Cpu) (p : Address) :=
  (scope rom profile base s size).protected p ∧ ¬openingOwned u p

def openingScope (c : Invocation rom profile base s size) (u : Cpu) : BorrowScope where
  shared p := (Crypto.Kzg.ProofImpl.X86_64.request u).shared p ∨ openingROM c u p ∨ (incoming u).Contains p
  exclusive := openingOwned u

def pointADX : Profile → Bool
  | .baseline => false
  | .sha => true

def openingAuthority (c : Invocation rom profile base s size) (u : Cpu) : Crypto.Baseline.Authority where
  readable := c.authority.readable
  writable p := c.authority.writable p ∧ openingOwned u p
  executable := c.authority.executable

def openingContext (c : Invocation rom profile base s size) (u : Cpu) : Crypto.Kzg.ProofImpl.X86_64.Context :=
  ⟨u,pointADX profile,openingAuthority c u⟩

include h a in
theorem opening_route : Delegated (scope rom profile base s size) (openingScope c u) := by
  constructor
  · rintro p (data|rom|link)
    · rw [opening_request a] at data
      rcases h.ready.opening_live p (.inl data) with setup | work
      · exact .inl (.inr (.inl setup))
      · exact .inr (.inr (.inl work))
    · exact rom.1
    · exact .inr (.inl (h.parent.link_inside h.stack p link))
  · rintro p (stack|work)
    · exact .inl (opening_inside h p stack)
    · rw [opening_request a] at work
      exact .inr (.inl (h.ready.opening_writes p work))

theorem opening_covers (c : Invocation rom profile base s size) (u : Cpu) (p : Address)
    (hit : (scope rom profile base s size).protected p) : (openingScope c u).protected p := by
  by_cases own : openingOwned u p
  · exact .inr own
  · exact .inl (.inr (.inl ⟨hit,own⟩))

end Crypto.Kzg.ComputeBlobKzgProof.X86_64
