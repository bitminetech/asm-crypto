import Proofs.KzgComputeCellsAndKzgProofs.X86Invocation
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.HMACSHA256 (disjoint_subsets)

variable {profile : Profile} {base : Val} {s u : Cpu} {n : Nat}
    {c : Invocation rom profile base s n} (h : AtCall c u) (args : ParseArgs base s u n)

def physicalParser : Crypto.Kzg.BlobToPoly.X86_64.PhysicalInvocation (parseBase base) := by
  have image := c.image.parseImage u h.fixed
  have route := args.delegate (rom := rom) (profile := profile) h.parent
  have stack := args.inside h.parent
  have work : ∀ p, (Crypto.Kzg.BlobToPoly.X86_64.outputArea u 4096).Contains p → (buffers s n).scratch.Contains p := by
    rw [args.output_area]
    exact h.ready.poly_inside
  have input : ∀ p, (Crypto.Kzg.BlobToPoly.X86_64.inputArea u 4096).Contains p → (buffers s n).input.Contains p := by
    rw [args.input_area]
    exact fun _ a => a

  have valid : ∀ r ∈ Crypto.Kzg.BlobToPoly.X86_64.fixedRegions (parseBase base) u, r.Valid := by
    intro r member
    rcases args.classify (rom := rom) (profile := profile) r member with static | rfl
    · exact c.mapping.constantsValid r static
    · exact h.incoming_valid
  have stk : ∀ r ∈ Crypto.Kzg.BlobToPoly.X86_64.fixedRegions (parseBase base) u, (Crypto.Kzg.BlobToPoly.X86_64.stackArea u).Disjoint r := by
    intro r member p hit
    rcases args.classify (rom := rom) (profile := profile) r member with static | rfl
    · exact c.mapping.constantsApart r static p (.inl (stack p hit.1)) hit.2
    · exact args.separate h.parent p ⟨hit.1,h.incoming_inside p hit.2⟩
  have out : ∀ r ∈ Crypto.Kzg.BlobToPoly.X86_64.fixedRegions (parseBase base) u, (Crypto.Kzg.BlobToPoly.X86_64.outputArea u 4096).Disjoint r := by
    intro r member p hit
    rcases args.classify (rom := rom) (profile := profile) r member with static | rfl
    · exact c.mapping.constantsApart r static p (.inr (.inl (work p hit.1))) hit.2
    · exact c.mapping.stackStorage p ⟨h.parent.link_inside h.stack p hit.2,work p hit.1⟩
  exact {
    cpu := u
    n := 4096
    authority := c.authority
    pc := args.pc
    live := h.live
    count := by unfold Crypto.Kzg.BlobToPoly.X86_64.countWord; rw [args.count_area]; exact h.count
    countAlign := by rw [args.count_area];exact c.image.countAlign
    image := image.image
    codeExec := image.codeExec
    stackRoom := Nat.le_trans (by decide) h.room
    stackAlign := h.align
    outputAlign := by rw [args.poly];exact h.ready.poly_aligned
    radixAlign := image.radixAlign
    poolAlign := image.poolAlign
    linkCanonical := h.link
    inputValid := by rw [args.input_area];exact h.ready.input
    outputValid := by rw [args.output_area];exact h.ready.poly_valid
    fixedValid := valid
    stackFixed := stk
    outputFixed := out
    stackOutput := disjoint_subsets c.mapping.stackStorage stack work
    stackInput := disjoint_subsets c.mapping.stackInput stack input
    outputInput := fun p hit => h.ready.inputScratch p ⟨input p hit.2,work p hit.1⟩
    readable := fun p v => c.readable p (route.protects p (v.elim Or.inl (fun a => .inr (.inl a))))
    writable := fun p v => c.writable p (route.exclusive p v)
    radixImage := image.radixImage
    modulusImage := image.modulusImage
    inverseImage := image.inverseImage
  }

def parser := (physicalParser h args).borrowed

end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
