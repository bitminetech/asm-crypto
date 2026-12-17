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
    {c : Invocation rom profile base s n} (h : AtCall c u) (args : CoeffArgs base s u n)
    (canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.EvalToCoeff.X86_64.poly u) (Crypto.X86_64.byteView u.mem) 4096)

namespace CoeffArgs
include h args

theorem apart (p : Val) (shared : (Crypto.Kzg.EvalToCoeff.X86_64.scope profile.coeff (coeffBase base) u).shared p)
    (own : (Crypto.Kzg.EvalToCoeff.X86_64.scope profile.coeff (coeffBase base) u).exclusive p) : False := by
  have route := args.delegate (rom := rom) (profile := profile) h.parent
  have use := route.exclusive p own
  obtain ⟨r,listed,hit⟩ := shared
  rcases args.classify (rom := rom) (profile := profile) r listed with fixed | link
  · exact c.mapping.constantsApart r fixed p use hit
  · rw [link] at hit
    have parent := h.parent.link_inside h.stack p hit
    rcases own with stack | rest
    · exact args.separate h.parent p ⟨stack,h.incoming_inside p hit⟩
    · rcases route.exclusive p (.inr rest) with st | storage | out | proof
      · rcases rest with table | poly
        · rw [args.table_area] at table
          exact c.mapping.stackStorage p ⟨st,h.ready.inverseRoots_inside p table⟩
        · rw [args.poly_area] at poly
          exact c.mapping.stackStorage p ⟨st,h.ready.poly_inside p poly⟩
      · exact c.mapping.stackStorage p ⟨parent,storage⟩
      · exact c.mapping.stackOutput p ⟨parent,out⟩
      · exact c.mapping.stackProof p ⟨parent,proof⟩

theorem valid (r : Region) (l : r ∈ Crypto.Kzg.EvalToCoeff.X86_64.fixedRegions profile.coeff (coeffBase base) u) : r.Valid := by
  rcases args.classify (rom := rom) (profile := profile) r l with fixed | rfl
  · exact c.mapping.constantsValid _ fixed
  · exact h.incoming_valid

end CoeffArgs

def coeffEntry : Crypto.Kzg.EvalToCoeff.X86_64.Invocation profile.coeff (coeffBase base) u := by
  have image := c.image.coeffImage u h.fixed
  have route := args.delegate (rom := rom) (profile := profile) h.parent
  have apart := CoeffArgs.apart h args
  have stack := args.inside h.parent
  have pol : ∀ p, (Crypto.Kzg.EvalToCoeff.X86_64.poly u).Contains p → (buffers s n).scratch.Contains p := by
    rw [args.poly_area]
    exact h.ready.poly_inside
  have table : ∀ p, (Crypto.Kzg.EvalToCoeff.X86_64.table u).Contains p → (buffers s n).scratch.Contains p := by
    rw [args.table_area]
    exact h.ready.inverseRoots_inside
  exact {
    authority := Crypto.Kzg.RootsOfUnity.Qualified.X86_64.restrict c.authority (Crypto.Kzg.EvalToCoeff.X86_64.scope profile.coeff (coeffBase base) u)
    pc := args.pc
    live := h.live
    stackSpace := h.room
    align := h.align
    destinationAligned := by rw [args.inverseRoots];exact h.ready.inverseRoots_aligned
    rootsAligned := image.rootsAligned
    inputAligned := image.inputAligned
    orderAligned := image.orderAligned
    strideAligned := image.strideAligned
    rootOrder := image.rootOrder
    reverseOrder := image.reverseOrder
    reverseStride := image.reverseStride
    returnAddress := h.link
    fixedValid := CoeffArgs.valid h args
    tableValid := by rw [args.table_area];exact h.ready.inverseRoots_valid
    polyValid := by rw [args.poly_area];exact h.ready.poly_valid
    polyAligned := by rw [args.poly];exact h.ready.poly_aligned
    canonicalInput := canonical
    stackPoly := disjoint_subsets c.mapping.stackStorage stack pol
    tablePoly := by rw [args.table_area,args.poly_area];exact fun p hit => h.ready.poly_inverseRoots p hit.symm
    polyFixed := fun r l p hit => apart p ⟨r,l,hit.2⟩ (.inr (.inr hit.1))
    flagAlign := image.flagAlign
    flagValue := image.flagValue
    frameFixed := fun r l p hit => apart p ⟨r,l,hit.2⟩ (.inl hit.1)
    tableFixed := fun r l p hit => apart p ⟨r,l,hit.2⟩ (.inr (.inl hit.1))
    frameTable := disjoint_subsets c.mapping.stackStorage stack table
    readable := fun p v => ⟨(c.readable p (route.protects p v)).1,(c.readable p (route.protects p v)).2,v⟩
    writable := fun p v => ⟨(c.writable p (route.exclusive p v)).1,(c.writable p (route.exclusive p v)).2,v⟩
    permissions := Crypto.Kzg.RootsOfUnity.Qualified.X86_64.restrict_scoped _ _
    parentCode := image.parentCode
    parentExecute := image.parentExecute
    reversalCode := image.reversalCode
    reversalExecute := image.reversalExecute
    rootsCode := image.rootsCode
    rootsExecute := image.rootsExecute
    multiplyCode := image.multiplyCode
    multiplyExecute := image.multiplyExecute
    generator := image.generator
    radix := image.radix
    modulus := image.modulus
    inverse := image.inverse
    rootExponent := image.rootExponent
    tableOne := image.tableOne
    powerOne := image.powerOne
  }

def coeffCallAt : Crypto.Kzg.EvalToCoeff.X86_64.Call profile.coeff (coeffBase base) where
  cpu := u
  ready := coeffEntry h args canonical
  image := (c.image.coeffFft u h.fixed).apply (coeffEntry h args canonical)

end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
