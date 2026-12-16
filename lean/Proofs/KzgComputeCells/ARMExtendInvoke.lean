import Proofs.KzgComputeCells.ARMInvocation
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.HMACSHA256 (disjoint_subsets)
variable {base : Word} {s u : State} {n : Nat}
    {c : Invocation base s n} (h : AtCall c u) (args : ExtendArgs base s u n)
    (canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.ExtendedCells.ARM64.coeff u) u.mem 4096)

namespace ExtendArgs
include h args

theorem apart (p : Word) (shared : (Crypto.Kzg.ExtendedCells.ARM64.scope (extendBase base) u).shared p)
    (own : (Crypto.Kzg.ExtendedCells.ARM64.scope (extendBase base) u).exclusive p) : False := by
  have route := args.delegate h.parent
  have use := route.exclusive p own
  obtain ⟨r,listed,hit⟩ := shared
  rcases args.classify r listed with fixed | coeff
  · exact c.mapping.constantsApart r fixed p use hit
  rw [coeff,args.coeff_area] at hit
  have coeffHit := hit
  rcases own with stack | table | poly | output
  · exact c.mapping.stackStorage p ⟨args.inside h.parent p stack,h.ready.poly_inside p coeffHit⟩
  · rw [args.table_area] at table
    exact h.ready.poly_forwardRoots p ⟨coeffHit,table⟩
  · rw [args.poly_area] at poly
    exact h.ready.poly_values p ⟨coeffHit,poly⟩
  · rw [args.output_area] at output
    exact h.ready.outputScratch p ⟨output,h.ready.poly_inside p coeffHit⟩

theorem valid (r : Region) (l : r ∈ Crypto.Kzg.ExtendedCells.ARM64.fixedRegions (extendBase base) u) : r.Valid := by
  rcases args.classify r l with fixed | rfl
  · exact c.mapping.constantsValid _ fixed
  · rw [args.coeff_area]
    exact h.ready.poly_valid

end ExtendArgs

def extendEntry : Crypto.Kzg.ExtendedCells.ARM64.Invocation (extendBase base) u := by
  have image := c.image.extendImage u h.fixed
  have route := args.delegate h.parent
  have apart := ExtendArgs.apart h args
  have stack := args.inside h.parent
  have pol : ∀ p, (Crypto.Kzg.ExtendedCells.ARM64.poly u).Contains p → (buffers s n).scratch.Contains p := by
    rw [args.poly_area]
    exact h.ready.values_inside
  have table : ∀ p, (Crypto.Kzg.ExtendedCells.ARM64.table u).Contains p → (buffers s n).scratch.Contains p := by
    rw [args.table_area]
    exact h.ready.forwardRoots_inside
  exact {
    pc := args.pc
    live := h.live
    rootsAlign := image.rootsAlign
    returnAlign := h.link
    enoughStack := h.room
    stackAlign := h.align
    tableAlign := by rw [args.forwardRoots];exact h.ready.forwardRoots_aligned
    tableValid := by rw [args.table_area];exact h.ready.forwardRoots_valid
    polyValid := by rw [args.poly_area];exact h.ready.values_valid
    polyAligned := by rw [args.values];exact h.ready.values_aligned
    canonicalInput := canonical
    coeffAligned := by rw [args.poly];exact h.ready.poly_aligned
    outputAligned := by rw [args.output];exact c.mapping.cellsAlignment
    outputValid := by rw [args.output_area];exact h.ready.output
    outputPoly := by rw [args.output_area];exact fun p hit => h.ready.outputScratch p ⟨hit.1,pol p hit.2⟩
    outputTable := by rw [args.output_area];exact fun p hit => h.ready.outputScratch p ⟨hit.1,table p hit.2⟩
    stackOutput := by rw [args.output_area];exact fun p hit => c.mapping.stackOutput p ⟨stack p hit.1,hit.2⟩
    outputFixed := fun r l p hit => apart p ⟨r,l,hit.2⟩ (.inr (.inr (.inr hit.1)))
    outputRead := fun p v => h.read p (.inr (route.exclusive p (.inr (.inr (.inr v)))))
    outputWrite := fun p v => h.write p (route.exclusive p (.inr (.inr (.inr v))))
    stackPoly := disjoint_subsets c.mapping.stackStorage stack pol
    tablePoly := by rw [args.table_area,args.poly_area];exact fun p hit => h.ready.values_forwardRoots p hit.symm
    polyFixed := fun r l p hit => apart p ⟨r,l,hit.2⟩ (.inr (.inr (.inl hit.1)))
    flagAlign := image.flagAlign
    flagValue := image.flagValue
    polyRead := fun p v => h.read p (.inr (route.exclusive p (.inr (.inr (.inl v)))))
    polyWrite := fun p v => h.write p (route.exclusive p (.inr (.inr (.inl v))))
    fixedValid := ExtendArgs.valid h args
    stackTable := disjoint_subsets c.mapping.stackStorage stack table
    stackFixed := fun r l p hit => apart p ⟨r,l,hit.2⟩ (.inl hit.1)
    tableFixed := fun r l p hit => apart p ⟨r,l,hit.2⟩ (.inr (.inl hit.1))
    stackRead := fun p v => h.read p (.inr (route.exclusive p (.inl v)))
    stackWrite := fun p v => h.write p (route.exclusive p (.inl v))
    tableRead := fun p v => h.read p (.inr (route.exclusive p (.inr (.inl v))))
    tableWrite := fun p v => h.write p (route.exclusive p (.inr (.inl v)))
    fixedRead := fun r l p hit => h.read p (route.shared p ⟨r,l,hit⟩)
    code := image.code
    rootsOrderAlignment := image.rootsOrderAlignment
    reversalOrderAlignment := image.reversalOrderAlignment
    reversalStrideAlignment := image.reversalStrideAlignment
    rootsOrder := image.rootsOrder
    reversalOrder := image.reversalOrder
    reversalStride := image.reversalStride
    exponentBytes := image.exponentBytes
    oneBytes := image.oneBytes
    powerOneBytes := image.powerOneBytes
    radixBytes := image.radixBytes
    modulusBytes := image.modulusBytes
    inverseBytes := image.inverseBytes
  }

def extendCallAt : Crypto.Kzg.ExtendedCells.ARM64.Call (extendBase base) where
  cpu := u
  ready := extendEntry h args canonical
  image := (c.image.extendImage u h.fixed).fft
  encoder := (c.image.extendImage u h.fixed).encoder

end Crypto.Kzg.ComputeCells.ARM64
