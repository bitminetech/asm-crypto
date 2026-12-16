import Proofs.KzgInterpolate.X86RootsEntry
import Proofs.KzgFrPow.X86MemoryBridge

set_option autoImplicit false

namespace Crypto.Kzg.Interpolate.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Kzg.FrPow.X86_64 (block_agrees same_cell_of_read)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (Wrapper wrapperArea restrict restrict_scoped stackArea tableArea)
open Crypto.X86_64 (byteView_read64)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

private theorem listed_wrapper (profile : Profile) (base : Val) (s : Cpu) (r : Wrapper) :
    wrapperArea (rootsBase profile base) r ∈ fixedRegions profile base s := by
  cases r <;> simp [fixedRegions, Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fixedRegions]

private theorem listed_multiply (profile : Profile) (base : Val) (s : Cpu) :
    Crypto.Kzg.FrMul.X86_64.codeRegion (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase profile base)) ∈
      fixedRegions profile base s := by
  simp [fixedRegions, Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fixedRegions]

private theorem native_wrapper (profile : Profile) (base : Val) (s : Cpu) (r : Wrapper) :
    wrapperArea (rootsBase profile base) r ∈ Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fixedRegions (rootsBase profile base) (rootEntry profile base s) := by
  cases r <;> simp [Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fixedRegions]

private theorem native_multiply (profile : Profile) (base : Val) (s : Cpu) :
    Crypto.Kzg.FrMul.X86_64.codeRegion (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase profile base)) ∈
      Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fixedRegions (rootsBase profile base) (rootEntry profile base s) := by
  simp [Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fixedRegions]

theorem Invocation.roots_keep_word {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) {r : Region}
    (listed : r ∈ fixedRegions profile base s) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    (rootEntry profile base s).mem.readSize .q (r.base + BitVec.ofNat 64 off) = s.mem.readSize .q (r.base + BitVec.ofNat 64 off) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact same_cell_of_read (c.root_fixed_bytes listed _
    (caller_region_contains_offset _ (c.fixedValid _ listed) _ (by have := j.isLt; omega)))

theorem Invocation.roots_keep_block {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) {r : Region}
    (listed : r ∈ fixedRegions profile base s) (fits : 32 ≤ r.bytes) :
    readLimbs (rootEntry profile base s).mem r.base = readLimbs s.mem r.base :=
  block_agrees _ (c.fixedValid _ listed) fits (fun p inside => same_cell_of_read (c.root_fixed_bytes listed p inside))

private theorem Invocation.child_link_valid {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) : (childLink s).Valid :=
  regionSlice_valid _ _ _ c.frame_valid (by change 328 + 8 ≤ 392; decide)

private theorem Invocation.root_frame_geometry {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) :
    (stackArea (rootEntry profile base s)).Disjoint (childLink s) := by
  rw [roots_stack_partition c.root_entry_stack]
  exact regionSlices_disjoint (frame s) 0 328 328 8 c.frame_valid (by decide) (by change 328 + 8 ≤ 392; decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
noncomputable def Invocation.native_roots {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) :
    Crypto.Kzg.RootsOfUnity.Qualified.X86_64.Invocation (rootsBase profile base) (rootEntry profile base s) 64 := by
  let authority := restrict c.authority (rootScope profile base s)
  have enough : 328 ≤ ((rootEntry profile base s).regs.get .rsp).toNat := by
    rw [c.root_entry_stack, childStack, BitVec.toNat_sub_of_le (by have := c.stackSpace; change 64 ≤ (s.regs.get .rsp).toNat; omega)]
    change 328 ≤ (s.regs.get .rsp).toNat - 64
    have := c.stackSpace
    omega
  have stackAlign : ((rootEntry profile base s).regs.get .rsp).toNat % 16 = 8 := by
    rw [c.root_entry_stack, childStack, BitVec.toNat_sub_of_le (by have := c.stackSpace; change 64 ≤ (s.regs.get .rsp).toNat; omega)]
    change ((s.regs.get .rsp).toNat - 64) % 16 = 8
    have := c.align
    have := c.stackSpace
    omega
  have space : ∀ p, (stackArea (rootEntry profile base s)).Contains p → (frame s).Contains p :=
    c.roots_stack_in_frame c.root_entry_stack
  have regions : ∀ r ∈ Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fixedRegions (rootsBase profile base) (rootEntry profile base s), r.Valid := by
    intro r listed
    rcases c.root_fixed_list listed with rfl | fixed
    · exact c.child_link_valid
    · exact c.fixedValid r fixed
  refine {
    authority := authority
    pc := by rw [c.root_entry_exact]
    live := ?_
    validOrder := ⟨6, by decide, by decide, rfl⟩
    input := ?_
    inputAlign := c.root_entry_rdi.symm ▸ c.inputAligned
    image := ?_
    codeExec := ?_
    multiplyImage := ?_
    multiplyExec := ?_
    stackSpace := enough
    align := stackAlign
    tableAlign := by rw [c.root_entry_rsi]; exact c.destinationAligned
    imageAlign := c.rootsAligned
    link := ?_
    tableValid := c.root_table ▸ c.tableValid
    fixedValid := regions
    stackFixed := ?_
    tableFixed := ?_
    stackTable := ?_
    readable := fun p h => ⟨(c.readable p (c.root_protected p h)).1, (c.readable p (c.root_protected p h)).2, h⟩
    writable := fun p h => ⟨(c.writable p (c.root_exclusive p h)).1, (c.writable p (c.root_exclusive p h)).2, h⟩
    generatorValue := ?_
    radix := ?_
    modulusBytes := ?_
    inverse := ?_
    exponentBytes := ?_
    oneBytes := ?_
    powerOneBytes := ?_
  }
  · rw [c.root_entry_exact]
    change (rootsReady profile base s).ms = none
    exact (ready_live profile base s).trans c.live
  · rw [c.root_entry_rdi]
    have listed : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.orderArea (rootsReferenceCpu profile base s) ∈ fixedRegions profile base s :=
      by simp [fixedRegions, Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fixedRegions]
    have kept := c.roots_keep_word listed 0 (by rfl)
    have address : (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.orderArea (rootsReferenceCpu profile base s)).base +
        BitVec.ofNat 64 0 = inputAddress base profile.rootsOrderDelta := by
      simp [Crypto.Kzg.RootsOfUnity.Qualified.X86_64.orderArea, rootsReferenceCpu]
    rw [address] at kept
    exact kept.trans c.rootOrder
  · intro r
    exact c.first.keeps_code ⟨(c.rootsExecute r).code, (c.rootsExecute r).separate⟩ (c.rootsCode r)
  · intro r i inside
    have grant := (c.rootsExecute r).code i inside
    have hit := caller_region_contains_offset _ (regions _ (native_wrapper profile base s r)) i inside
    exact ⟨grant.1, grant.2, ⟨_, native_wrapper profile base s r, hit⟩⟩
  · exact c.first.keeps_code ⟨c.multiplyExecute.code, c.multiplyExecute.separate⟩ c.multiplyCode
  · intro i inside
    have grant := c.multiplyExecute.code i inside
    have hit := caller_region_contains_offset _ (regions _ (native_multiply profile base s)) i inside
    exact ⟨grant.1, grant.2, ⟨_, native_multiply profile base s, hit⟩⟩
  · rw [c.root_entry_link]
    exact (c.parentExecute.code 38 (by cases profile <;> decide +kernel)).1
  · intro r listed p hits
    rcases c.root_fixed_list listed with rfl | fixed
    · exact c.root_frame_geometry p hits
    · exact c.frameFixed r fixed p ⟨space p hits.1, hits.2⟩
  · intro r listed p hits
    rw [c.root_table] at hits
    rcases c.root_fixed_list listed with rfl | fixed
    · exact c.frameTable p ⟨c.link_in_frame p hits.2, hits.1⟩
    · exact c.tableFixed r fixed p hits
  · rw [c.root_table]
    exact fun p hits => c.frameTable p ⟨space p hits.1, hits.2⟩
  · have fixed : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.generatorLiteral (rootsBase profile base) ∈ fixedRegions profile base s :=
      by simp [fixedRegions, Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fixedRegions]
    have kept := c.roots_keep_word fixed 0 (by rfl)
    change (rootEntry profile base s).mem.readSize .q
      ((Crypto.Kzg.RootsOfUnity.Qualified.X86_64.generatorLiteral (rootsBase profile base)).base + 0#64) = _ at kept
    rw [BitVec.add_zero] at kept
    exact kept.trans c.generator
  · exact (congrArg (·.value) (c.roots_keep_block (by simp [fixedRegions,
      Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fixedRegions]) (by rfl))).trans c.radix
  · have fixed : Crypto.Kzg.FrMul.X86_64.poolRegion (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase profile base)) ∈
        fixedRegions profile base s := by simp [fixedRegions, Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fixedRegions]
    have limb (off : Nat) (fit : off + 8 ≤ 40) :
        Crypto.Kzg.FrMul.X86_64.constantWord (rootEntry profile base s)
          (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase profile base)) off =
        Crypto.Kzg.FrMul.X86_64.constantWord s
          (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase profile base)) off := by
      simpa only [Crypto.Kzg.FrMul.X86_64.constantWord, Crypto.Kzg.FrMul.X86_64.poolRegion,
        BitVec.add_assoc, ← BitVec.ofNat_add] using c.roots_keep_word fixed off fit
    rw [Crypto.Kzg.FrMul.X86_64.correctionConstants, limb 0 (by decide), limb 8 (by decide),
      limb 16 (by decide), limb 24 (by decide)]
    exact c.modulus
  · have fixed : Crypto.Kzg.FrMul.X86_64.poolRegion (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase profile base)) ∈
        fixedRegions profile base s := by simp [fixedRegions, Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fixedRegions]
    have keep := c.roots_keep_word fixed 32 (by change 32 + 8 ≤ 40; decide)
    have equal : Crypto.Kzg.FrMul.X86_64.constantWord (rootEntry profile base s) (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase profile base)) 32 =
        Crypto.Kzg.FrMul.X86_64.constantWord s (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase profile base)) 32 := by
      simpa only [Crypto.Kzg.FrMul.X86_64.constantWord, Crypto.Kzg.FrMul.X86_64.poolRegion,
        BitVec.add_assoc, ← BitVec.ofNat_add] using keep
    exact equal.trans c.inverse
  · intro i
    have fixed : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.exponentPool (rootsBase profile base) ∈ fixedRegions profile base s :=
      by simp [fixedRegions, Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fixedRegions]
    exact (c.roots_keep_word fixed (8 * i.val)
      (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)).trans (c.rootExponent i)
  · have fixed : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.tableOnePool (rootsBase profile base) ∈ fixedRegions profile base s :=
      by simp [fixedRegions, Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fixedRegions]
    exact (c.roots_keep_block fixed (by rfl)).trans c.tableOne
  · have fixed : Crypto.Kzg.FrPow.X86_64.linkedOne (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.powerBase (rootsBase profile base)) ∈
        fixedRegions profile base s := by simp [fixedRegions, Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fixedRegions]
    exact (c.roots_keep_block fixed (by rfl)).trans c.powerOne

end Crypto.Kzg.Interpolate.X86_64
