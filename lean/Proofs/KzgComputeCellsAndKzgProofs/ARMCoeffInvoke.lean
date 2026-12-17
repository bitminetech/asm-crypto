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
    {c : Invocation rom base s n} (h : AtCall c u) (args : CoeffArgs base s u n)
    (canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.EvalToCoeff.ARM64.poly u) u.mem 4096)

namespace CoeffArgs
include h args

theorem apart (p : Word) (shared : (Crypto.Kzg.EvalToCoeff.ARM64.scope (coeffBase base) u).shared p)
    (own : (Crypto.Kzg.EvalToCoeff.ARM64.scope (coeffBase base) u).exclusive p) : False := by
  have route := args.delegate (rom := rom) h.parent
  have use := route.exclusive p own
  obtain ⟨r,listed,hit⟩ := shared
  exact c.mapping.constantsApart r (args.classify (rom := rom) r listed) p use hit

theorem valid (r : Region) (l : r ∈ Crypto.Kzg.EvalToCoeff.ARM64.fixedRegions (coeffBase base) u) : r.Valid := by
  exact c.mapping.constantsValid _ (args.classify (rom := rom) r l)

end CoeffArgs

def coeffEntry : Crypto.Kzg.EvalToCoeff.ARM64.Invocation (coeffBase base) u := by
  have image := c.image.coeffImage u h.fixed
  have route := args.delegate (rom := rom) h.parent
  have apart := CoeffArgs.apart h args
  have stack := args.inside h.parent
  have pol : ∀ p, (Crypto.Kzg.EvalToCoeff.ARM64.poly u).Contains p → (buffers s n).scratch.Contains p := by
    rw [args.poly_area]
    exact h.ready.poly_inside
  have table : ∀ p, (Crypto.Kzg.EvalToCoeff.ARM64.table u).Contains p → (buffers s n).scratch.Contains p := by
    rw [args.table_area]
    exact h.ready.inverseRoots_inside
  exact {
    pc := args.pc
    live := h.live
    rootsAlign := image.rootsAlign
    returnAlign := h.link
    enoughStack := h.room
    stackAlign := h.align
    tableAlign := by rw [args.inverseRoots];exact h.ready.inverseRoots_aligned
    tableValid := by rw [args.table_area];exact h.ready.inverseRoots_valid
    polyValid := by rw [args.poly_area];exact h.ready.poly_valid
    polyAligned := by rw [args.poly];exact h.ready.poly_aligned
    canonicalInput := canonical
    stackPoly := disjoint_subsets c.mapping.stackStorage stack pol
    tablePoly := by rw [args.table_area,args.poly_area];exact fun p hit => h.ready.poly_inverseRoots p hit.symm
    polyFixed := fun r l p hit => apart p ⟨r,l,hit.2⟩ (.inr (.inr hit.1))
    flagAlign := image.flagAlign
    flagValue := image.flagValue
    polyRead := fun p v => h.read p (.inr (route.exclusive p (.inr (.inr v))))
    polyWrite := fun p v => h.write p (route.exclusive p (.inr (.inr v)))
    fixedValid := CoeffArgs.valid h args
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

def coeffCallAt : Crypto.Kzg.EvalToCoeff.ARM64.Call (coeffBase base) where
  cpu := u
  ready := coeffEntry h args canonical
  image := (c.image.coeffImage u h.fixed).fft

end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
