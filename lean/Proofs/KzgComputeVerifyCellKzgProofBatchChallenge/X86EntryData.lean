import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Ownership
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Frame
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice stackRegion stackRegion_slice regionSlice_inside regionSlice_valid
  regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister)

def resultSlot (s : Cpu) : Region := ⟨s.regs.get .rsp + 8#64,8⟩

def stack (s : Cpu) := stackRegion (s.regs.get .rsp) 2648

structure EntryData (s : Cpu) (b : Buffers) (q : Request) (fixed : Region → Prop) : Prop where
  regions : Allocation b q (stack s) fixed
  enough : 2648 ≤ (s.regs.get .rsp).toNat
  aligned : (s.regs.get .rsp).toNat % 16 = 8
  headers : b.Headers q (byteView s.mem)
  payload : b.Payload q (byteView s.mem)
  live : s.ms = none
  commitments : s.regs.get .rdi = b.commitments.region.base
  commitmentIndices : s.regs.get .rsi = b.commitmentIndices.region.base
  cellIndices : s.regs.get .rdx = b.cellIndices.region.base
  cells : s.regs.get .rcx = b.cells.region.base
  proofs : s.regs.get .r8 = b.proofs.region.base
  dest : s.regs.get .r9 = b.scratch.base
  link : fixed (linkSlot s)
  arg : fixed (resultSlot s)
  result : s.mem.readSize .q (s.regs.get .rsp + 8#64) = b.challenge
  target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

variable {s u : Cpu} {b : Buffers} {q : Request} {fixed : Region → Prop}

theorem spill_eq (s : Cpu) : spill s = regionSlice (stack s) 2600 48 := by
  rw [stack,stackRegion_slice _ _ _ _ (by decide)]
  rfl

namespace EntryData

variable (a : EntryData s b q fixed)
include a

theorem spill_valid : (spill s).Valid := by
  rw [spill_eq]
  exact regionSlice_valid _ _ _ a.regions.stackValid (by change _ ≤ 2648; decide)

theorem spill_inside : ∀ p, (spill s).Contains p → (stack s).Contains p := by
  rw [spill_eq]
  exact regionSlice_inside _ _ _ a.regions.stackValid (by change _ ≤ 2648; decide)

theorem spill_apart {r : Region} (away : (stack s).Disjoint r) : (spill s).Disjoint r :=
  fun p hit => away p ⟨a.spill_inside p hit.1,hit.2⟩

omit a in
theorem local_eq (s : Cpu) : locals (saved s) = regionSlice (stack s) 2576 24 := by
  rw [stack,stackRegion_slice _ _ _ _ (by decide),locals,saved,framed_stack]

theorem local_inside : ∀ p, (locals (saved s)).Contains p → (stack s).Contains p := by
  rw [local_eq]
  exact regionSlice_inside _ _ _ a.regions.stackValid (by change _ ≤ 2648; decide)

theorem local_frame : LocalFrame (saved s) b := by
  refine ⟨?_,fun p h => a.regions.stackStorage p ⟨a.local_inside p h.2,h.1⟩,
    fun r hr p h => a.regions.stackInput r hr p ⟨a.local_inside p h.1,h.2⟩⟩
  rw [local_eq]
  exact regionSlice_valid _ _ _ a.regions.stackValid (by change _ ≤ 2648;decide)

theorem local_spill : (locals (saved s)).Disjoint (spill s) := by
  rw [local_eq,spill_eq]
  exact regionSlices_disjoint _ _ _ _ _ a.regions.stackValid (by decide) (by change _ ≤ 2648;decide)

theorem stack_fixed {r : Region} (h : fixed r) : (stack s).Disjoint r :=
  fun p hit => a.regions.constantsApart r h p (.inl hit.1) hit.2

theorem arguments : Arguments (saved s) b q := by
  obtain ⟨h,p⟩ := saved_inputs a.regions.toValid a.spill_valid
    (fun r hr => a.spill_apart (a.regions.stackInput r hr))
    (a.spill_apart a.regions.stackStorage) a.headers a.payload
  have reg (r : GPR) (outside : GPR.rsp ≠ r) : (saved s).regs.get r = s.regs.get r := by
    simp only [saved,framed,saveSlots,List.foldl_cons,List.foldl_nil,saveRegister,
      Regs.get_set_ne _ _ _ _ outside]
  exact ⟨h,p,a.live,(reg _ (by decide)).trans a.commitments,(reg _ (by decide)).trans a.commitmentIndices,
    (reg _ (by decide)).trans a.cellIndices,(reg _ (by decide)).trans a.cells,
    (reg _ (by decide)).trans a.proofs,(reg _ (by decide)).trans a.dest,a.local_frame⟩

#print axioms arguments
end EntryData
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
