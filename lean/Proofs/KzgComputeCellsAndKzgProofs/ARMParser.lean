import Proofs.KzgComputeCellsAndKzgProofs.ARMInvocation
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.HMACSHA256 (disjoint_subsets)

variable {base : Word} {s u : State} {n : Nat}
    {c : Invocation rom base s n} (h : AtCall c u) (args : ParseArgs base s u n)

def parser : Crypto.Kzg.BlobToPoly.ARM64.Invocation (parseBase base) := by
  have image := c.image.parseImage u h.fixed
  have route := args.delegate (rom := rom) h.parent
  have stack := args.inside h.parent
  have work : ∀ p, (Crypto.Kzg.BlobToPoly.ARM64.outputArea u 4096).Contains p → (buffers s n).scratch.Contains p := by
    rw [args.output_area]
    exact h.ready.poly_inside
  have input : ∀ p, (Crypto.Kzg.BlobToPoly.ARM64.inputArea u 4096).Contains p → (buffers s n).input.Contains p := by
    rw [args.input_area]
    exact fun _ a => a
  exact {
    cpu := u
    n := 4096
    pc := args.pc
    live := h.live
    count := by unfold Crypto.Kzg.BlobToPoly.ARM64.countWord; rw [args.count_area]; exact h.count
    countAligned := by rw [args.count_area];exact c.image.countAlign
    loaded := image.loaded
    stackSpace := Nat.le_trans (by decide) h.room
    stackAligned := h.align
    linkAligned := h.link
    outputAligned := by rw [args.poly];exact h.ready.poly_aligned
    modulusAligned := image.modulusAligned
    radixAligned := image.radixAligned
    outputValid := by rw [args.output_area];exact h.ready.poly_valid
    inputValid := by rw [args.input_area];exact h.ready.input
    fixedValid := fun r l => c.mapping.constantsValid _ (args.classify (rom := rom) r l)
    stackOutput := disjoint_subsets c.mapping.stackStorage stack work
    stackInput := disjoint_subsets c.mapping.stackInput stack input
    outputInput := fun p hit => h.ready.inputScratch p ⟨input p hit.2,work p hit.1⟩
    stackFixed := fun r l p hit => c.mapping.constantsApart _ (args.classify (rom := rom) r l) p (.inl (stack p hit.1)) hit.2
    outputFixed := fun r l p hit => c.mapping.constantsApart _ (args.classify (rom := rom) r l) p (.inr (.inl (work p hit.1))) hit.2
    stackReadable := fun p v => h.read p (.inr (.inl (stack p v)))
    stackWritable := fun p v => h.write p (.inl (stack p v))
    outputWritable := fun p v => h.write p (.inr (.inl (work p v)))
    inputReadable := fun p v => h.read p (.inl (.inl (input p v)))
    fixedReadable := fun r l p v => h.read p (.inl (.inr (.inr ⟨r,args.classify (rom := rom) r l,v⟩)))
    radixMatch := image.radixMatch
    constantsMatch := image.constantsMatch
    inverseMatch := image.inverseMatch
  }

end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
