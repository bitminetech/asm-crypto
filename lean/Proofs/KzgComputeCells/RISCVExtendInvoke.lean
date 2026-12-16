import Proofs.KzgComputeCells.RISCVInvocation
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.HMACSHA256 (disjoint_subsets)
variable {base : Addr} {s u : CPU} {n : Nat}
    {c : Invocation base s n} (h : AtCall c u) (args : ExtendArgs base s u n)
    (canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.ExtendedCells.RISCV64.coeff u) u.mem 4096)

namespace ExtendArgs
include h args

theorem apart (p : Addr) (shared : (Crypto.Kzg.ExtendedCells.RISCV64.scope (extendBase base) u).shared p)
    (own : (Crypto.Kzg.ExtendedCells.RISCV64.scope (extendBase base) u).exclusive p) : False := by
  have route := args.delegate h.parent
  have use := route.exclusive p own
  rcases args.classify p shared with ⟨r,fixed,hit⟩ | coeff
  · exact c.mapping.constantsApart r fixed p use hit
  rw [args.coeff_area] at coeff
  rcases own with stack | table | poly | output
  · exact c.mapping.stackStorage p ⟨args.inside h.parent p stack,h.ready.poly_inside p coeff⟩
  · rw [args.table_area] at table
    exact h.ready.poly_forwardRoots p ⟨coeff,table⟩
  · rw [args.poly_area] at poly
    exact h.ready.poly_values p ⟨coeff,poly⟩
  · rw [args.output_area] at output
    exact h.ready.outputScratch p ⟨output,h.ready.poly_inside p coeff⟩

theorem valid (r : Region) (l : r ∈ Crypto.Kzg.ExtendedCells.RISCV64.constants (extendBase base) u) : r.Valid := by
  rw [extend_fixed base s u] at l
  rcases List.mem_append.mp l with v | k
  · exact c.mapping.constantsValid _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr v))))))))))))
  · rw [List.mem_singleton.mp k,args.coeff_area]
    exact h.ready.poly_valid

end ExtendArgs

def extendEntry : Crypto.Kzg.ExtendedCells.RISCV64.Invocation (extendBase base) u := by
  have image := c.image.extendImage u h.fixed
  have route := args.delegate h.parent
  have apart := ExtendArgs.apart h args
  have stack := args.inside h.parent
  have pol : ∀ p, (Crypto.Kzg.ExtendedCells.RISCV64.poly u).Contains p → (buffers s n).scratch.Contains p := by
    rw [args.poly_area]
    exact h.ready.values_inside
  have table : ∀ p, (Crypto.Kzg.ExtendedCells.RISCV64.table u).Contains p → (buffers s n).scratch.Contains p := by
    rw [args.table_area]
    exact h.ready.forwardRoots_inside
  exact {
    pc := args.pc
    wrapperAlign := image.wrapperAlign
    enoughStack := h.room
    stackAlign := h.align
    returnAlign := h.link
    tableAlign := by rw [args.forwardRoots];exact h.ready.forwardRoots_aligned
    rootsAlign := image.rootsAlign
    inputAlign := image.inputAlign
    orderAlign := image.orderAlign
    strideAlign := image.strideAlign
    rootOrder := image.rootOrder
    reverseOrder := image.reverseOrder
    reverseStride := image.reverseStride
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
    outputFixed := fun p hit fix => apart p fix (.inr (.inr (.inr hit)))
    outputRead := fun p v => h.read p (.inr (route.exclusive p (.inr (.inr (.inr v)))))
    outputWrite := fun p v => h.write p (route.exclusive p (.inr (.inr (.inr v))))
    stackPoly := disjoint_subsets c.mapping.stackStorage stack pol
    tablePoly := by rw [args.table_area,args.poly_area];exact fun p hit => h.ready.values_forwardRoots p hit.symm
    polyFixed := fun p hit fix => apart p fix (.inr (.inr (.inl hit)))
    flagAlign := image.flagAlign
    flagValue := image.flagValue
    polyRead := fun p v => h.read p (.inr (route.exclusive p (.inr (.inr (.inl v)))))
    polyWrite := fun p v => h.write p (route.exclusive p (.inr (.inr (.inl v))))
    codeValid := c.mapping.constantsValid _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
    reversalValid := c.mapping.constantsValid _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
    rootCodeValid := fun i => c.mapping.constantsValid _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i,rfl⟩))))))))))))
    poolValid := ExtendArgs.valid h args
    stackTable := disjoint_subsets c.mapping.stackStorage stack table
    stackFixed := fun p hit fix => apart p fix (.inl hit)
    tableFixed := fun p hit fix => apart p fix (.inr (.inl hit))
    stackRead := fun p v => h.read p (.inr (route.exclusive p (.inl v)))
    stackWrite := fun p v => h.write p (route.exclusive p (.inl v))
    tableRead := fun p v => h.read p (.inr (route.exclusive p (.inr (.inl v))))
    tableWrite := fun p v => h.write p (route.exclusive p (.inr (.inl v)))
    poolRead := fun r l p hit => h.read p (route.shared p (.inr (.inr (.inr ⟨r,l,hit⟩))))
    encoderBytes := image.encoderBytes
    encoderExec := image.encoderExec
    wrapperBytes := image.wrapperBytes
    reversalBytes := image.reversalBytes
    rootsBytes := image.rootsBytes
    wrapperExec := image.wrapperExec
    reversalExec := image.reversalExec
    rootExec := image.rootExec
    exponentBytes := image.exponentBytes
    tableOne := image.tableOne
    powerOne := image.powerOne
    radix := image.radix
    modulus := image.modulus
    inverse := image.inverse
  }

def extendCallAt : Crypto.Kzg.ExtendedCells.RISCV64.Call (extendBase base) where
  cpu := u
  ready := extendEntry h args canonical
  image := (c.image.extendImage u h.fixed).fft
  encoder := (c.image.extendImage u h.fixed).encoder

end Crypto.Kzg.ComputeCells.RISCV64
