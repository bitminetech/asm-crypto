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
    {c : Invocation rom base s n} (h : AtCall c u) (args : CoeffArgs base s u n)
    (canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.EvalToCoeff.RISCV64.poly u) u.mem 4096)

namespace CoeffArgs
include h args

theorem apart (p : Addr) (shared : (Crypto.Kzg.EvalToCoeff.RISCV64.scope (coeffBase base) u).shared p)
    (own : (Crypto.Kzg.EvalToCoeff.RISCV64.scope (coeffBase base) u).exclusive p) : False := by
  have route := args.delegate (rom := rom) h.parent
  have use := route.exclusive p own
  obtain ⟨r,fixed,hit⟩ := args.classify p shared
  exact c.mapping.constantsApart r fixed p use hit

theorem valid (r : Region) (l : r ∈ Crypto.Kzg.EvalToCoeff.RISCV64.constants (coeffBase base) u) : r.Valid := by
  rw [coeff_fixed base s u] at l
  exact c.mapping.constantsValid _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl l)))))))))

end CoeffArgs

def coeffEntry : Crypto.Kzg.EvalToCoeff.RISCV64.Invocation (coeffBase base) u := by
  have image := c.image.coeffImage u h.fixed
  have route := args.delegate (rom := rom) h.parent
  have apart := CoeffArgs.apart h args
  have stack := args.inside h.parent
  have pol : ∀ p, (Crypto.Kzg.EvalToCoeff.RISCV64.poly u).Contains p → (buffers s n).scratch.Contains p := by
    rw [args.poly_area]
    exact h.ready.poly_inside
  have table : ∀ p, (Crypto.Kzg.EvalToCoeff.RISCV64.table u).Contains p → (buffers s n).scratch.Contains p := by
    rw [args.table_area]
    exact h.ready.inverseRoots_inside
  exact {
    pc := args.pc
    wrapperAlign := image.wrapperAlign
    enoughStack := h.room
    stackAlign := h.align
    returnAlign := h.link
    tableAlign := by rw [args.inverseRoots];exact h.ready.inverseRoots_aligned
    rootsAlign := image.rootsAlign
    inputAlign := image.inputAlign
    orderAlign := image.orderAlign
    strideAlign := image.strideAlign
    rootOrder := image.rootOrder
    reverseOrder := image.reverseOrder
    reverseStride := image.reverseStride
    tableValid := by rw [args.table_area];exact h.ready.inverseRoots_valid
    polyValid := by rw [args.poly_area];exact h.ready.poly_valid
    polyAligned := by rw [args.poly];exact h.ready.poly_aligned
    canonicalInput := canonical
    stackPoly := disjoint_subsets c.mapping.stackStorage stack pol
    tablePoly := by rw [args.table_area,args.poly_area];exact fun p hit => h.ready.poly_inverseRoots p hit.symm
    polyFixed := fun p hit fix => apart p fix (.inr (.inr hit))
    flagAlign := image.flagAlign
    flagValue := image.flagValue
    polyRead := fun p v => h.read p (.inr (route.exclusive p (.inr (.inr v))))
    polyWrite := fun p v => h.write p (route.exclusive p (.inr (.inr v)))
    codeValid := c.mapping.constantsValid _ (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
    reversalValid := c.mapping.constantsValid _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
    rootCodeValid := fun i => c.mapping.constantsValid _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i,rfl⟩))))))))
    poolValid := CoeffArgs.valid h args
    stackTable := disjoint_subsets c.mapping.stackStorage stack table
    stackFixed := fun p hit fix => apart p fix (.inl hit)
    tableFixed := fun p hit fix => apart p fix (.inr (.inl hit))
    stackRead := fun p v => h.read p (.inr (route.exclusive p (.inl v)))
    stackWrite := fun p v => h.write p (route.exclusive p (.inl v))
    tableRead := fun p v => h.read p (.inr (route.exclusive p (.inr (.inl v))))
    tableWrite := fun p v => h.write p (route.exclusive p (.inr (.inl v)))
    poolRead := fun r l p hit => h.read p (route.shared p (.inr (.inr (.inr ⟨r,l,hit⟩))))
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

def coeffCallAt : Crypto.Kzg.EvalToCoeff.RISCV64.Call (coeffBase base) where
  cpu := u
  ready := coeffEntry h args canonical
  image := (c.image.coeffImage u h.fixed).fft

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
