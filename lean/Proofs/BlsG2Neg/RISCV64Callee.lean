import Proofs.BlsG2Neg.RISCV64CallReady

namespace Crypto.BlsG2Neg.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access InRegion)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.BlsFp2Neg.RISCV64 (Boundary Permissions ReadWindow WriteWindow)
open Crypto.BlsFp2Neg.ARM64 (readCoefficients)
open Crypto.BlsG1Neg.RISCV64 (frameBase frameMemory)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)

local notation "calleeSource" => Crypto.BlsFp2Neg.RISCV64.left
local notation "calleeDestination" => Crypto.BlsFp2Neg.RISCV64.destination
local notation "calleeStack" => Crypto.BlsFp2Neg.RISCV64.stack
local notation "calleePool" => Crypto.BlsFp2Neg.RISCV64.constants

def afterFp2 (s : CPU) : CPU := Crypto.BlsFp2Neg.RISCV64.execute (called s)

theorem Ready.source_region {base : Addr} {c : Invocation base} (r : Ready c) :
    calleeSource (called c.cpu) = coordinateRegion (RISCV64.source c.cpu) 1 := by
  unfold Crypto.BlsFp2Neg.RISCV64.left coordinateRegion
  rw [r.source]

theorem Ready.destination_region {base : Addr} {c : Invocation base} (r : Ready c) :
    calleeDestination (called c.cpu) = coordinateRegion (RISCV64.destination c.cpu) 1 := by
  unfold Crypto.BlsFp2Neg.RISCV64.destination coordinateRegion
  rw [r.destination]

theorem Ready.pool_region {base : Addr} {c : Invocation base} (r : Ready c) :
    calleePool (called c.cpu) = poolRegion base := by
  unfold Crypto.BlsFp2Neg.RISCV64.constants Crypto.BlsFp2Neg.RISCV64.calleeAddr
  rw [r.pc]
  rfl

theorem Ready.stack_region {base : Addr} {c : Invocation base} (r : Ready c) :
    calleeStack (called c.cpu) = ⟨(frameRegion c.cpu).base, 112⟩ := by
  unfold Crypto.BlsFp2Neg.RISCV64.stack Crypto.Poly1305.RISCV64.savedBase frameRegion
  rw [r.stack, frameBase, BitVec.sub_sub]
  rfl

theorem Ready.stack_inside {base : Addr} {c : Invocation base} (r : Ready c) {p : Addr}
    (inside : (calleeStack (called c.cpu)).Contains p) : (frameRegion c.cpu).Contains p := by
  rw [r.stack_region] at inside
  change (frameRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (frameRegion c.cpu).base.toNat + 112 at inside
  change (frameRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (frameRegion c.cpu).base.toNat + 224
  omega

theorem Ready.stack_disjoint_own {base : Addr} {c : Invocation base} (r : Ready c) :
    (calleeStack (called c.cpu)).Disjoint (ownFrame c.cpu) := by
  rw [r.stack_region]
  intro p both
  change ((frameRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (frameRegion c.cpu).base.toNat + 112) ∧
    ((ownFrame c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (ownFrame c.cpu).base.toNat + 112) at both
  rw [c.frameAddress, c.outerFrameAddress] at both
  have h := c.stackRoom
  omega

private theorem modular_address (p off : Addr) (n : Nat) (divides : n ∣ 2 ^ 64)
    (aligned : p.toNat % n = 0) (advance : off.toNat % n = 0) : (p + off).toNat % n = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ divides, Nat.add_mod, aligned, advance, Nat.zero_add, Nat.zero_mod]

theorem Invocation.callee_even {base : Addr} (c : Invocation base) : (calleeBase base).toNat % 2 = 0 := by
  unfold calleeBase
  exact modular_address _ _ _ (by decide) (by have := c.baseAligned; omega) (by decide)

theorem Invocation.leaf_even {base : Addr} (c : Invocation base) :
    (Image.address base .coefficient).toNat % 2 = 0 := by
  change (calleeBase base + BitVec.ofInt 64 Crypto.BlsFp2Neg.riscvReferenceDelta).toNat % 2 = 0
  exact modular_address _ _ _ (by decide) c.callee_even (by decide)

theorem Invocation.pool_aligned {base : Addr} (c : Invocation base) : (poolRegion base).base.toNat % 8 = 0 := by
  change ((base + BitVec.ofInt 64 riscvFp2NegDelta) + BitVec.ofInt 64 Crypto.BlsFp2Neg.riscvReferenceDelta +
    BitVec.ofNat 64 Crypto.BlsFpNeg.riscvModulusOffset).toNat % 8 = 0
  rw [BitVec.add_assoc, BitVec.add_assoc]
  exact modular_address _ _ _ (by decide) c.baseAligned (by decide)

theorem Ready.boundary {base : Addr} {c : Invocation base} (r : Ready c) : Boundary (called c.cpu) := by
  have linked : ((called c.cpu).reg 1#5).toNat % 2 = 0 := by
    rw [r.link, resume]
    exact modular_address _ _ _ (by decide) (by have := c.baseAligned; omega) (by decide)
  have stackValid : (calleeStack (called c.cpu)).Valid := by
    rw [r.stack_region]
    have extent := c.frameExtent
    change (frameRegion c.cpu).base.toNat + 224 ≤ 2 ^ 64 at extent
    change (frameRegion c.cpu).base.toNat + 112 ≤ 2 ^ 64
    omega
  have stackLeft : (calleeStack (called c.cpu)).Disjoint (calleeSource (called c.cpu)) := by
    rw [r.source_region]
    exact fun p both => c.frameSource p ⟨r.stack_inside both.1, coordinate_inside c.inputExtent 1 both.2⟩
  have stackOutput : (calleeStack (called c.cpu)).Disjoint (calleeDestination (called c.cpu)) := by
    rw [r.destination_region]
    exact fun p both => c.frameDestination p ⟨r.stack_inside both.1, coordinate_inside c.outputExtent 1 both.2⟩
  have stackPool : (calleeStack (called c.cpu)).Disjoint (calleePool (called c.cpu)) := by
    rw [r.pool_region]
    exact fun p both => c.separation p (.inr (.inl both.2)) (.inr (r.stack_inside both.1))
  have dstPool : (calleeDestination (called c.cpu)).Disjoint (calleePool (called c.cpu)) := by
    rw [r.destination_region, r.pool_region]
    exact fun p both => c.separation p (.inr (.inl both.2)) (.inl (coordinate_inside c.outputExtent 1 both.1))
  have aliasInput : (calleeDestination (called c.cpu)).base = (calleeSource (called c.cpu)).base ∨
      (calleeDestination (called c.cpu)).Disjoint (calleeSource (called c.cpu)) := by
    rw [r.destination_region, r.source_region]
    change coordinate (RISCV64.destination c.cpu) 1 = coordinate (RISCV64.source c.cpu) 1 ∨ _
    exact (coordinate_alias c.inputExtent c.outputExtent c.sameOrDisjoint 1).imp Eq.symm
      (fun separate p both => separate p ⟨both.2, both.1⟩)
  refine ⟨by rw [r.pc]; exact c.callee_even, linked, ?_, ?_, ?_, stackValid, stackLeft, stackOutput, stackPool,
    dstPool, aliasInput, r.canonical, ?_⟩
  · rw [r.destination_region]
    exact coordinate_valid c.outputExtent 1
  · rw [r.source_region]
    exact coordinate_valid c.inputExtent 1
  · rw [r.pool_region]
    exact c.poolExtent
  · rw [r.pool_region]
    exact r.constant

private theorem read_window {r : Region} {s : CPU} (valid : r.Valid) (aligned : r.base.toNat % 8 = 0)
    (ready : ∀ p, r.Contains p → s.mem.canRead p 1 = true) : ReadWindow r s.mem := by
  intro off alignedOffset fits
  have within : InRegion r.base r.bytes (r.base + BitVec.ofNat 64 off) .double :=
    ⟨off, fits, alignedOffset, rfl⟩
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Bool.and_eq_true, beq_iff_eq]
  exact ⟨within.aligned aligned, caller_region_read _ _ valid ready off 8 fits⟩

private theorem write_window {r : Region} {s : CPU} (valid : r.Valid) (aligned : r.base.toNat % 8 = 0)
    (ready : ∀ p, r.Contains p → s.mem.canWrite p 1 = true) : WriteWindow r s.mem := by
  intro off alignedOffset fits
  have within : InRegion r.base r.bytes (r.base + BitVec.ofNat 64 off) .double :=
    ⟨off, fits, alignedOffset, rfl⟩
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Bool.and_eq_true, beq_iff_eq]
  exact ⟨within.aligned aligned, caller_region_write _ _ valid ready off 8 fits⟩

private theorem read_after {base : Addr} {c : Invocation base} (r : Ready c) {p : Addr}
    (permission : c.cpu.mem.canRead p 1 = true) : (called c.cpu).mem.canRead p 1 = true := by
  rw [r.memory, c.memory_prepared, writeCoordinate, writeCoordinate, frameMemory]
  exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ permission))

private theorem write_after {base : Addr} {c : Invocation base} (r : Ready c) {p : Addr}
    (permission : c.cpu.mem.canWrite p 1 = true) : (called c.cpu).mem.canWrite p 1 = true := by
  rw [r.memory, c.memory_prepared, writeCoordinate, writeCoordinate, frameMemory]
  simpa only [writeWords_canWrite] using permission

theorem Ready.permissions {base : Addr} {c : Invocation base} (r : Ready c) : Permissions (called c.cpu) (called c.cpu) := by
  have stackAligned : (calleeStack (called c.cpu)).base.toNat % 8 = 0 := by
    rw [r.stack_region]
    change (frameRegion c.cpu).base.toNat % 8 = 0
    rw [c.frameAddress]
    have space := c.stackRoom
    have aligned := c.stackAligned
    omega
  refine ⟨read_window r.boundary.leftValid ?_ ?_, read_window r.boundary.tableValid ?_ ?_,
    write_window r.boundary.dstValid ?_ ?_, read_window r.boundary.stackValid stackAligned ?_,
    write_window r.boundary.stackValid stackAligned ?_⟩
  · rw [r.source_region]
    exact modular_address _ _ _ (by decide) c.inputAligned (by decide)
  · rw [r.source_region]
    exact fun p h => read_after r (c.readable p (.inl (coordinate_inside c.inputExtent 1 h)))
  · rw [r.pool_region]
    exact c.pool_aligned
  · rw [r.pool_region]
    exact fun p h => read_after r (c.readable p (.inr (.inr h)))
  · rw [r.destination_region]
    exact modular_address _ _ _ (by decide) c.outputAligned (by decide)
  · rw [r.destination_region]
    exact fun p h => write_after r (c.writable p (.inl (coordinate_inside c.outputExtent 1 h)))
  · exact fun p h => read_after r (c.readable p (.inr (.inl (r.stack_inside h))))
  · exact fun p h => write_after r (c.writable p (.inr (r.stack_inside h)))

end Crypto.BlsG2Neg.RISCV64
