import Proofs.KzgComputeCellsAndKzgProofs.RISCVInvocation
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.HMACSHA256 (disjoint_subsets)

variable {base : Addr} {s u : CPU} {n : Nat}
    {c : Invocation rom base s n} (h : AtCall c u) (args : ParseArgs base s u n)

include h args in
theorem ParseArgs.shares (p : Addr) (shared : (Crypto.Kzg.BlobToPoly.RISCV64.scope (parseBase base) u 4096).shared p) :
    (scope rom base s n).shared p := by
  rcases shared with ⟨i,code⟩ | pool | radix | input | count
  · exact .inr (.inr ⟨Crypto.Kzg.BlobToPoly.RISCV64.imageArea (parseBase base) i,.inr (.inr (.inl ⟨i,rfl⟩)),code⟩)
  · exact .inr (.inr ⟨Crypto.Kzg.BlobToPoly.RISCV64.poolArea (parseBase base),.inr (.inr (.inr (.inl rfl))),pool⟩)
  · exact .inr (.inr ⟨Crypto.Kzg.BlobToPoly.RISCV64.radixArea (parseBase base),.inr (.inr (.inr (.inr (.inl rfl)))),radix⟩)
  · rw [args.input_area] at input
    exact .inl input
  · rw [args.count_area] at count
    exact .inr (.inr ⟨countArea base,count_listed (rom := rom) base s,count⟩)

def parser : Crypto.Kzg.BlobToPoly.RISCV64.Invocation (parseBase base) := by
  have image := c.image.parseImage u h.fixed
  have route := args.delegate (rom := rom) h.parent
  have stack := args.inside h.parent
  have work : ∀ p, (Crypto.Kzg.BlobToPoly.RISCV64.outputArea u 4096).Contains p → (buffers s n).scratch.Contains p := by
    rw [args.output_area]
    exact h.ready.poly_inside
  have input : ∀ p, (Crypto.Kzg.BlobToPoly.RISCV64.inputArea u 4096).Contains p → (buffers s n).input.Contains p := by
    rw [args.input_area]
    exact fun _ a => a
  exact {
    cpu := u
    n := 4096
    pc := args.pc
    count := by unfold Crypto.Kzg.BlobToPoly.RISCV64.countWord; rw [args.count_area]; exact h.count
    countAlign := by rw [args.count_area];exact c.image.countAlign
    countValid := by rw [args.count_area];exact c.mapping.constantsValid _ (count_listed (rom := rom) base s)
    countRead := fun p v => h.read p (route.shared p (.inr (.inr (.inr (.inr v)))))
    images := image.images
    imageValid := fun i => c.mapping.constantsValid _ (.inr (.inr (.inl ⟨i,rfl⟩)))
    executable := image.executable
    codeAlign := image.codeAlign
    stackAlign := h.align
    returnAlign := h.link
    outputAlign := by rw [args.poly];exact h.ready.poly_aligned
    poolAlign := image.poolAlign
    radixAlign := image.radixAlign
    stackRoom := Nat.le_trans (by decide) h.room
    outputValid := by rw [args.output_area];exact h.ready.poly_valid
    inputValid := by rw [args.input_area];exact h.ready.input
    poolValid := c.mapping.constantsValid _ (.inr (.inr (.inr (.inl rfl))))
    radixValid := c.mapping.constantsValid _ (.inr (.inr (.inr (.inr (.inl rfl)))))
    stackOutput := disjoint_subsets c.mapping.stackStorage stack work
    separated := fun p sh hit => c.mapping.apart p (ParseArgs.shares h args p sh) (route.exclusive p hit)
    stackRead := fun p v => h.read p (.inr (.inl (stack p v)))
    stackWrite := fun p v => h.write p (.inl (stack p v))
    outputWrite := fun p v => h.write p (.inr (.inl (work p v)))
    inputRead := fun p v => h.read p (.inl (.inl (input p v)))
    poolRead := fun p hit => h.read p (route.shared p (.inr (.inl hit)))
    radixRead := fun p hit => h.read p (route.shared p (.inr (.inr (.inl hit))))
    radix := image.radix
    constants := image.constants
    inverse := image.inverse
  }

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
