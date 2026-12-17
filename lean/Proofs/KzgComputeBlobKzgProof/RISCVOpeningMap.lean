import Proofs.KzgComputeBlobKzgProof.RISCVInvocation
import Proofs.KzgComputeBlobKzgProof.Storage
import Proofs.KzgProofImpl.RISCVEqual

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open EthLib.Cryptography.Kzg (TrustedSetup)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort

variable {rom : Region → Prop} {base : Addr} {s u v : CPU} {size : Nat} {c : Invocation rom base s size}

structure OpeningArgs (base : Addr) (s u : CPU) (size : Nat) : Prop where
  pc : u.pc = openingBase base
  setup : u.reg 10#5 = (buffers s size).settings
  poly : u.reg 11#5 = (buffers s size).poly.base
  scalar : u.reg 12#5 = (buffers s size).scalar.base
  arena : u.reg 13#5 = (buffers s size).arena.base
  point : u.reg 14#5 = (buffers s size).point.base
  value : u.reg 15#5 = (buffers s size).value.base

variable (h : AtCall c u) (a : OpeningArgs base s u size)

include a in
theorem opening_request : Crypto.Kzg.ProofImpl.RISCV64.request u = (buffers s size).opening := by
  unfold Crypto.Kzg.ProofImpl.RISCV64.request
  rw [a.setup,a.poly,a.scalar,a.arena,a.point,a.value]
  rfl

include h in
theorem opening_inside : ∀ p, (Crypto.Kzg.ProofImpl.RISCV64.layoutAt u).area.Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.reg 2#5) 1728).Contains p → _
  rw [h.stack]
  exact stack_child (used := 112) c.enough (by decide)

include h in
theorem opening_separate : (Crypto.Kzg.ProofImpl.RISCV64.layoutAt u).area.Disjoint (localFrame s) := by
  change (stackRegion (u.reg 2#5) 1728).Disjoint _
  rw [h.stack]
  exact stack_separate (used := 112) c.enough (by decide)

include h a in
theorem opening_layout : Crypto.Kzg.ProofImpl.Layout (Crypto.Kzg.ProofImpl.RISCV64.request u) (Crypto.Kzg.ProofImpl.RISCV64.layoutAt u) := by
  rw [opening_request a]
  refine ⟨h.ready.opening_valid,h.ready.opening_aligned,Crypto.Kzg.ProofImpl.RISCV64.stack_good u (by have := h.room;omega),?_,?_⟩
  · change ((u.reg 2#5) - 112#64).toNat % 16 = 0
    have room := h.room
    have align := h.align
    rw [BitVec.toNat_sub_of_le (by change 112 ≤ (u.reg 2#5).toNat;omega)]
    change ((u.reg 2#5).toNat - 112) % 16 = 0
    omega
  · intro p hit st
    rcases h.ready.opening_live p hit with setup | work
    · exact c.mapping.stackSetup p ⟨opening_inside h p st,setup⟩
    · exact c.mapping.stackStorage p ⟨opening_inside h p st,work⟩

def openingOwned (u : CPU) (p : Address) :=
  (Crypto.Kzg.ProofImpl.RISCV64.layoutAt u).area.Contains p ∨ (Crypto.Kzg.ProofImpl.RISCV64.request u).writable p

def openingROM (c : Invocation rom base s size) (u : CPU) (p : Address) :=
  (scope rom base s size).protected p ∧ ¬openingOwned u p

def openingScope (c : Invocation rom base s size) (u : CPU) : BorrowScope where
  shared p := (Crypto.Kzg.ProofImpl.RISCV64.request u).shared p ∨ openingROM c u p
  exclusive := openingOwned u

noncomputable def openingContext (c : Invocation rom base s size) (u : CPU) : Crypto.Kzg.ProofImpl.RISCV64.Context :=
  ⟨Crypto.Kzg.Evaluate.RISCV64.restrictedCPU (openingScope c u) u⟩

include h a in
theorem opening_route : Delegated (scope rom base s size) (openingScope c u) := by
  constructor
  · rintro p (data|rom)
    · rw [opening_request a] at data
      rcases h.ready.opening_live p (.inl data) with setup | work
      · exact .inl (.inr (.inl setup))
      · exact .inr (.inr (.inl work))
    · exact rom.1
  · rintro p (stack|work)
    · exact .inl (opening_inside h p stack)
    · rw [opening_request a] at work
      exact .inr (.inl (h.ready.opening_writes p work))

theorem opening_covers (c : Invocation rom base s size) (u : CPU) (p : Address)
    (hit : (scope rom base s size).protected p) : (openingScope c u).protected p := by
  by_cases own : openingOwned u p
  · exact .inr own
  · exact .inl (.inr ⟨hit,own⟩)

end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
