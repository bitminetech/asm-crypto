import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86BeforeCall
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Region Address)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice frame_base_end regionSlice
  regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.Kzg.ComputeChallenge (stack_child child_stack)

variable {s u : Cpu} {b : Buffers} {q : Request} {fixed : Region → Prop}

/-- The child budget excludes all words still live in the caller. -/
structure ChildStack (s u : Cpu) : Prop where
  level : u.regs.get .rsp = s.regs.get .rsp - 80#64
  room : 2568 ≤ (u.regs.get .rsp).toNat
  align : (u.regs.get .rsp).toNat % 16 = 8
  inside : ∀ d ≤ 2568, ∀ p, (stackRegion (u.regs.get .rsp) d).Contains p → (stack s).Contains p
  separate : ∀ d ≤ 2568, (stackRegion (u.regs.get .rsp) d).Disjoint (spill s)
  localArea : ∀ d ≤ 2568, (stackRegion (u.regs.get .rsp) d).Disjoint (locals (saved s))
  link : (linkSlot u).Valid
  held : ∀ p, (linkSlot u).Contains p → (stack s).Contains p
  localLink : (linkSlot u).Disjoint (locals (saved s))
  spillLink : (linkSlot u).Disjoint (spill s)
  below : ∀ d ≤ 2568, (stackRegion (u.regs.get .rsp) d).Disjoint (linkSlot u)

theorem EntryData.child_stack (a : EntryData s b q fixed)
    (level : u.regs.get .rsp = s.regs.get .rsp - 80#64) : ChildStack s u := by
  have room := a.enough
  have aligned := a.aligned
  have top := frame_base_end (s.regs.get .rsp) 80 (by omega)
  have unpack (d : Nat) (fit : d ≤ 2568) :
      stackRegion (u.regs.get .rsp) d = regionSlice (stack s) (2648-(80+d)) d := by
    rw [level]
    exact Crypto.Kzg.ComputeChallenge.child_stack _ _ _ _ (by omega)
  have slot : linkSlot u = regionSlice (stack s) 2568 8 := by
    rw [stack,stackRegion_slice _ _ _ _ (by decide),linkSlot,level]
  constructor
  · exact level
  · rw [level]
    change (s.regs.get .rsp - 80#64).toNat + 80 = _ at top
    omega
  · rw [level]
    change (s.regs.get .rsp - 80#64).toNat + 80 = _ at top
    omega
  · intro d fit
    rw [unpack d fit]
    exact regionSlice_inside _ _ _ a.regions.stackValid (by change _ ≤ 2648;omega)
  · intro d fit
    rw [unpack d fit,spill_eq]
    exact regionSlices_disjoint _ _ _ _ _ a.regions.stackValid (by omega) (by change _ ≤ 2648;omega)
  · intro d fit
    rw [unpack d fit,local_eq]
    exact regionSlices_disjoint _ _ _ _ _ a.regions.stackValid (by omega) (by change _ ≤ 2648;omega)
  · rw [slot]
    exact regionSlice_valid _ _ _ a.regions.stackValid (by change _ ≤ 2648;decide)
  · rw [slot]
    exact regionSlice_inside _ _ _ a.regions.stackValid (by change _ ≤ 2648;decide)
  · rw [slot,local_eq]
    exact regionSlices_disjoint _ _ _ _ _ a.regions.stackValid (by decide) (by change _ ≤ 2648;decide)
  · rw [slot,spill_eq]
    exact regionSlices_disjoint _ _ _ _ _ a.regions.stackValid (by decide) (by change _ ≤ 2648;decide)
  · intro d fit
    rw [unpack d fit,slot]
    exact regionSlices_disjoint _ _ _ _ _ a.regions.stackValid (by omega) (by change _ ≤ 2648;omega)

#print axioms EntryData.child_stack
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
