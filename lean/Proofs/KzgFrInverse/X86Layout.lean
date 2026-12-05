import Proofs.KzgFrInverse.X86Initialization

namespace Crypto.Kzg.FrInverse.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.BlsG1Neg (copyRegion)

theorem Invocation.inside_stack {base : Val} (c : Invocation base) (off bytes : Nat)
    (fits : off + bytes ≤ 232) :
    ∀ p, (regionSlice (totalStack c.cpu) off bytes).Contains p → (totalStack c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stack_extent fits

theorem Invocation.slice_valid {base : Val} (c : Invocation base) (off bytes : Nat)
    (fits : off + bytes ≤ 232) : (regionSlice (totalStack c.cpu) off bytes).Valid :=
  regionSlice_valid _ _ _ c.stack_extent fits

theorem Invocation.slice_disjoint {base : Val} (c : Invocation base) (off bytes start length : Nat)
    (l : off + bytes ≤ 232) (r : start + length ≤ 232) (apart : off + bytes ≤ start ∨ start + length ≤ off) :
    (regionSlice (totalStack c.cpu) off bytes).Disjoint (regionSlice (totalStack c.cpu) start length) := by
  rcases apart with low | high
  · exact regionSlices_disjoint (totalStack c.cpu) off bytes start length c.stack_extent low r
  · intro p seen
    exact regionSlices_disjoint (totalStack c.cpu) start length off bytes c.stack_extent high l p ⟨seen.2, seen.1⟩

theorem Invocation.copy_addresses {base : Val} (c : Invocation base) :
    copyRegion ((baseCopyInput c.cpu).regs.get .rcx) 4 = inputArea c.cpu ∧
      copyRegion ((baseCopyInput c.cpu).regs.get .rdx) 4 = copySlot c.cpu ∧
      copyRegion ((oneCopyInput c.cpu).regs.get .rcx) 4 = linkedOne base ∧
      copyRegion ((oneCopyInput c.cpu).regs.get .rdx) 4 = accumulatorSlot c.cpu := by
  have setup := c.setup_pointers
  constructor
  · exact congrArg (fun p => (⟨p, 32⟩ : Region)) setup.src
  constructor
  · exact congrArg (fun p => (⟨p, 32⟩ : Region)) setup.dst
  constructor
  · exact congrArg (fun p => (⟨p, 32⟩ : Region)) setup.oneSrc
  · exact congrArg (fun p => (⟨p, 32⟩ : Region)) setup.oneDst

theorem Invocation.initial_stack {base : Val} (c : Invocation base) :
    roundStack (initialized c.cpu) = innerFrame c.cpu ∧
      accumulator (initialized c.cpu) = (accumulatorSlot c.cpu).base ∧
      copyAddress (initialized c.cpu) = (copySlot c.cpu).base := by
  have setup := c.setup_pointers
  refine ⟨?_, setup.scanSP, ?_⟩
  · have address : (initialized c.cpu).regs.get .rsp - 48#64 = (totalStack c.cpu).base + 0#64 := by
      rw [setup.scanSP]
      change (totalStack c.cpu).base + 48#64 - 48#64 = _
      rw [BitVec.add_sub_cancel, BitVec.add_zero]
    exact congrArg (fun p => (⟨p, 112⟩ : Region)) address
  · change (initialized c.cpu).regs.get .rsp + 32#64 = _
    rw [setup.scanSP]
    change (totalStack c.cpu).base + 48#64 + 32#64 = (totalStack c.cpu).base + 80#64
    rw [BitVec.add_assoc]
    rfl

theorem Invocation.saved_area_bases {base : Val} (c : Invocation base) :
    savedBase c.cpu = (inverseSaved c.cpu).base ∧
      savedBase (entersPower c.cpu) = (powerSaved c.cpu).base := by
  constructor
  · unfold savedBase inverseSaved regionSlice totalStack Crypto.HMACSHA256.stackRegion
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · rw [savedBase, c.setup_pointers.entrySP, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl

end Crypto.Kzg.FrInverse.X86_64
