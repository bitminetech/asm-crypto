import Proofs.KzgComputeCells.X86Invocation
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.HMACSHA256 (disjoint_subsets)
variable {profile : Profile} {base : Val} {s u : Cpu} {n : Nat}
    {c : Invocation profile base s n} (h : AtCall c u) (args : ExtendArgs base s u n)
    (canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.ExtendedCells.X86_64.coeff u) (Crypto.X86_64.byteView u.mem) 4096)

namespace ExtendArgs
include h args

theorem apart (p : Val) (shared : (Crypto.Kzg.ExtendedCells.X86_64.scope profile.extend (extendBase base) u).shared p)
    (own : (Crypto.Kzg.ExtendedCells.X86_64.scope profile.extend (extendBase base) u).exclusive p) : False := by
  have route := args.delegate (profile := profile) h.parent
  have use := route.exclusive p own
  obtain ⟨r,listed,hit⟩ := shared
  rcases args.classify (profile := profile) r listed with fixed | link | coeff
  · exact c.mapping.constantsApart r fixed p use hit
  · rw [link] at hit
    have parent := h.parent.link_inside h.stack p hit
    rcases own with stack | rest
    · exact args.separate h.parent p ⟨stack,h.incoming_inside p hit⟩
    · rcases route.exclusive p (.inr rest) with st | storage | out
      · rcases rest with table | poly | output
        · rw [args.table_area] at table
          exact c.mapping.stackStorage p ⟨st,h.ready.forwardRoots_inside p table⟩
        · rw [args.poly_area] at poly
          exact c.mapping.stackStorage p ⟨st,h.ready.values_inside p poly⟩
        · rw [args.output_area] at output
          exact c.mapping.stackOutput p ⟨st,output⟩
      · exact c.mapping.stackStorage p ⟨parent,storage⟩
      · exact c.mapping.stackOutput p ⟨parent,out⟩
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

theorem valid (r : Region) (l : r ∈ Crypto.Kzg.ExtendedCells.X86_64.fixedRegions profile.extend (extendBase base) u) : r.Valid := by
  rcases args.classify (profile := profile) r l with fixed | rfl | rfl
  · exact c.mapping.constantsValid _ fixed
  · exact h.incoming_valid
  · rw [args.coeff_area]
    exact h.ready.poly_valid

end ExtendArgs

def extendEntry : Crypto.Kzg.ExtendedCells.X86_64.Invocation profile.extend (extendBase base) u := by
  have image := c.image.extendImage u h.fixed
  have route := args.delegate (profile := profile) h.parent
  have apart := ExtendArgs.apart h args
  have stack := args.inside h.parent
  have pol : ∀ p, (Crypto.Kzg.ExtendedCells.X86_64.poly u).Contains p → (buffers s n).scratch.Contains p := by
    rw [args.poly_area]
    exact h.ready.values_inside
  have table : ∀ p, (Crypto.Kzg.ExtendedCells.X86_64.table u).Contains p → (buffers s n).scratch.Contains p := by
    rw [args.table_area]
    exact h.ready.forwardRoots_inside
  exact {
    authority := Crypto.Kzg.RootsOfUnity.Qualified.X86_64.restrict c.authority (Crypto.Kzg.ExtendedCells.X86_64.scope profile.extend (extendBase base) u)
    pc := args.pc
    live := h.live
    stackSpace := h.room
    align := h.align
    destinationAligned := by rw [args.forwardRoots];exact h.ready.forwardRoots_aligned
    rootsAligned := image.rootsAligned
    inputAligned := image.inputAligned
    orderAligned := image.orderAligned
    strideAligned := image.strideAligned
    rootOrder := image.rootOrder
    reverseOrder := image.reverseOrder
    reverseStride := image.reverseStride
    returnAddress := h.link
    fixedValid := ExtendArgs.valid h args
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
    stackPoly := disjoint_subsets c.mapping.stackStorage stack pol
    tablePoly := by rw [args.table_area,args.poly_area];exact fun p hit => h.ready.values_forwardRoots p hit.symm
    polyFixed := fun r l p hit => apart p ⟨r,l,hit.2⟩ (.inr (.inr (.inl hit.1)))
    flagAlign := image.flagAlign
    flagValue := image.flagValue
    frameFixed := fun r l p hit => apart p ⟨r,l,hit.2⟩ (.inl hit.1)
    tableFixed := fun r l p hit => apart p ⟨r,l,hit.2⟩ (.inr (.inl hit.1))
    frameTable := disjoint_subsets c.mapping.stackStorage stack table
    readable := fun p v => ⟨(c.readable p (route.protects p v)).1,(c.readable p (route.protects p v)).2,v⟩
    writable := fun p v => ⟨(c.writable p (route.exclusive p v)).1,(c.writable p (route.exclusive p v)).2,v⟩
    permissions := Crypto.Kzg.RootsOfUnity.Qualified.X86_64.restrict_scoped _ _
    encoderCode := image.encoderCode
    encoderExecute := image.encoderExecute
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

def extendCallAt : Crypto.Kzg.ExtendedCells.X86_64.Call profile.extend (extendBase base) where
  cpu := u
  ready := extendEntry h args canonical
  image := (c.image.extendFft u h.fixed).apply (extendEntry h args canonical)
  encoder := (c.image.extendImage u h.fixed).encoder

end Crypto.Kzg.ComputeCells.X86_64
