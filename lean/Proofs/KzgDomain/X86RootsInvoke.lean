import Proofs.KzgDomain.X86RootsEntry

set_option autoImplicit false

namespace Crypto.Kzg.Domain.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Kzg.FrInverse.X86_64 (block_agrees same_cell_of_read)
open Crypto.Kzg.RootsOfUnity.X86_64 (Wrapper wrapperArea restrict restrict_scoped stackArea tableArea)
open Crypto.X86_64 (byteView_read64)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

private theorem listed_wrapper (base : Val) (s : Cpu) (r : Wrapper) :
    wrapperArea (rootsBase base) r ∈ fixedRegions base s := by
  cases r <;> simp [fixedRegions, Crypto.Kzg.RootsOfUnity.X86_64.fixedRegions]

private theorem listed_multiply (base : Val) (s : Cpu) :
    Crypto.Kzg.FrMul.X86_64.codeRegion (Crypto.Kzg.RootsOfUnity.X86_64.multiplyBase (rootsBase base)) ∈
      fixedRegions base s := by
  simp [fixedRegions, Crypto.Kzg.RootsOfUnity.X86_64.fixedRegions]

private theorem native_wrapper (base : Val) (s : Cpu) (r : Wrapper) :
    wrapperArea (rootsBase base) r ∈ Crypto.Kzg.RootsOfUnity.X86_64.fixedRegions (rootsBase base) (rootEntry s) := by
  cases r <;> simp [Crypto.Kzg.RootsOfUnity.X86_64.fixedRegions]

private theorem native_multiply (base : Val) (s : Cpu) :
    Crypto.Kzg.FrMul.X86_64.codeRegion (Crypto.Kzg.RootsOfUnity.X86_64.multiplyBase (rootsBase base)) ∈
      Crypto.Kzg.RootsOfUnity.X86_64.fixedRegions (rootsBase base) (rootEntry s) := by
  simp [Crypto.Kzg.RootsOfUnity.X86_64.fixedRegions]

theorem Invocation.roots_keep_word {base : Val} {s : Cpu} (c : Invocation base s) {r : Region}
    (listed : r ∈ fixedRegions base s) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    (rootEntry s).mem.readSize .q (r.base + BitVec.ofNat 64 off) = s.mem.readSize .q (r.base + BitVec.ofNat 64 off) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact same_cell_of_read (c.root_fixed_bytes listed _
    (caller_region_contains_offset _ (c.fixedValid _ listed) _ (by have := j.isLt; omega)))

theorem Invocation.roots_keep_block {base : Val} {s : Cpu} (c : Invocation base s) {r : Region}
    (listed : r ∈ fixedRegions base s) (fits : 32 ≤ r.bytes) :
    readLimbs (rootEntry s).mem r.base = readLimbs s.mem r.base :=
  block_agrees _ (c.fixedValid _ listed) fits (fun p inside => same_cell_of_read (c.root_fixed_bytes listed p inside))

private theorem Invocation.child_link_valid {base : Val} {s : Cpu} (c : Invocation base s) : (childLink s).Valid :=
  regionSlice_valid _ _ _ c.frame_valid (by change 296 + 8 ≤ 360; decide)

private theorem Invocation.root_frame_geometry {base : Val} {s : Cpu} (c : Invocation base s) :
    (stackArea (rootEntry s)).Disjoint (childLink s) := by
  rw [roots_stack_partition c.root_entry_stack]
  exact regionSlices_disjoint (frame s) 0 296 296 8 c.frame_valid (by decide) (by change 296 + 8 ≤ 360; decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
noncomputable def Invocation.native_roots {base : Val} {s : Cpu} (c : Invocation base s) :
    Crypto.Kzg.RootsOfUnity.X86_64.Invocation (rootsBase base) (rootEntry s) 4096 := by
  let authority := restrict c.authority (rootScope base s)
  have enough : 296 ≤ ((rootEntry s).regs.get .rsp).toNat := by
    rw [c.root_entry_stack, childStack, BitVec.toNat_sub_of_le (by have := c.stackSpace; change 64 ≤ (s.regs.get .rsp).toNat; omega)]
    change 296 ≤ (s.regs.get .rsp).toNat - 64
    have := c.stackSpace
    omega
  have stackAlign : ((rootEntry s).regs.get .rsp).toNat % 16 = 8 := by
    rw [c.root_entry_stack, childStack, BitVec.toNat_sub_of_le (by have := c.stackSpace; change 64 ≤ (s.regs.get .rsp).toNat; omega)]
    change ((s.regs.get .rsp).toNat - 64) % 16 = 8
    have := c.align
    have := c.stackSpace
    omega
  have space : ∀ p, (stackArea (rootEntry s)).Contains p → (frame s).Contains p :=
    c.roots_stack_in_frame c.root_entry_stack
  have regions : ∀ r ∈ Crypto.Kzg.RootsOfUnity.X86_64.fixedRegions (rootsBase base) (rootEntry s), r.Valid := by
    intro r listed
    rcases c.root_fixed_list listed with rfl | fixed
    · exact c.child_link_valid
    · exact c.fixedValid r fixed
  refine {
    authority := authority
    pc := by rw [c.root_entry_exact]
    live := ?_
    validOrder := ⟨12, by decide, by decide, rfl⟩
    input := c.root_entry_rsi
    image := ?_
    code := ?_
    multiplyImage := ?_
    multiplyCode := ?_
    stackSpace := enough
    align := stackAlign
    tableAlign := by rw [c.root_entry_rdi]; exact c.destinationAligned
    imageAlign := c.rootsAligned
    link := ?_
    tableValid := c.root_table ▸ c.tableValid
    fixedValid := regions
    stackFixed := ?_
    tableFixed := ?_
    stackTable := ?_
    readable := fun p h => ⟨(c.readable p (c.root_protected p h)).1, (c.readable p (c.root_protected p h)).2, h⟩
    writable := fun p h => ⟨(c.writable p (c.root_exclusive p h)).1, (c.writable p (c.root_exclusive p h)).2, h⟩
    permissions := restrict_scoped _ _
    radix := ?_
    modulusBytes := ?_
    inverse := ?_
    exponentBytes := ?_
    oneBytes := ?_
    powerOneBytes := ?_
  }
  · rw [c.root_entry_exact]
    change (rootsReady s).ms = none
    exact (ready_live s).trans c.live
  · intro r
    exact c.first.keeps_code ⟨(c.rootsExecute r).code, (c.rootsExecute r).separate⟩ (c.rootsCode r)
  · intro r
    refine ⟨?_, fun p allowed writes => c.stableWX p allowed.1 writes.1⟩
    intro i inside
    have grant := (c.rootsExecute r).code i inside
    have hit := caller_region_contains_offset _ (regions _ (native_wrapper base s r)) i inside
    exact ⟨grant.1, grant.2, .inl ⟨_, native_wrapper base s r, hit⟩⟩
  · exact c.first.keeps_code ⟨c.multiplyExecute.code, c.multiplyExecute.separate⟩ c.multiplyCode
  · refine ⟨?_, fun p allowed writes => c.stableWX p allowed.1 writes.1⟩
    intro i inside
    have grant := c.multiplyExecute.code i inside
    have hit := caller_region_contains_offset _ (regions _ (native_multiply base s)) i inside
    exact ⟨grant.1, grant.2, .inl ⟨_, native_multiply base s, hit⟩⟩
  · rw [c.root_entry_link]
    exact (c.parentExecute.code 27 (by decide +kernel)).1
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
  · exact (congrArg (·.value) (c.roots_keep_block (by simp [fixedRegions,
      Crypto.Kzg.RootsOfUnity.X86_64.fixedRegions]) (by rfl))).trans c.radix
  · have fixed : Crypto.Kzg.FrMul.X86_64.poolRegion (Crypto.Kzg.RootsOfUnity.X86_64.multiplyBase (rootsBase base)) ∈
        fixedRegions base s := by simp [fixedRegions, Crypto.Kzg.RootsOfUnity.X86_64.fixedRegions]
    have limb (off : Nat) (fit : off + 8 ≤ 40) :
        Crypto.Kzg.FrMul.X86_64.constantWord (rootEntry s)
          (Crypto.Kzg.RootsOfUnity.X86_64.multiplyBase (rootsBase base)) off =
        Crypto.Kzg.FrMul.X86_64.constantWord s
          (Crypto.Kzg.RootsOfUnity.X86_64.multiplyBase (rootsBase base)) off := by
      simpa only [Crypto.Kzg.FrMul.X86_64.constantWord, Crypto.Kzg.FrMul.X86_64.poolRegion,
        BitVec.add_assoc, ← BitVec.ofNat_add] using c.roots_keep_word fixed off fit
    rw [Crypto.Kzg.FrMul.X86_64.correctionConstants, limb 0 (by decide), limb 8 (by decide),
      limb 16 (by decide), limb 24 (by decide)]
    exact c.modulus
  · have fixed : Crypto.Kzg.FrMul.X86_64.poolRegion (Crypto.Kzg.RootsOfUnity.X86_64.multiplyBase (rootsBase base)) ∈
        fixedRegions base s := by simp [fixedRegions, Crypto.Kzg.RootsOfUnity.X86_64.fixedRegions]
    have keep := c.roots_keep_word fixed 32 (by change 32 + 8 ≤ 40; decide)
    have equal : Crypto.Kzg.FrMul.X86_64.constantWord (rootEntry s) (Crypto.Kzg.RootsOfUnity.X86_64.multiplyBase (rootsBase base)) 32 =
        Crypto.Kzg.FrMul.X86_64.constantWord s (Crypto.Kzg.RootsOfUnity.X86_64.multiplyBase (rootsBase base)) 32 := by
      simpa only [Crypto.Kzg.FrMul.X86_64.constantWord, Crypto.Kzg.FrMul.X86_64.poolRegion,
        BitVec.add_assoc, ← BitVec.ofNat_add] using keep
    exact equal.trans c.inverse
  · intro i
    have fixed : Crypto.Kzg.RootsOfUnity.X86_64.exponentPool (rootsBase base) ∈ fixedRegions base s :=
      by simp [fixedRegions, Crypto.Kzg.RootsOfUnity.X86_64.fixedRegions]
    exact (c.roots_keep_word fixed (8 * i.val)
      (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)).trans (c.rootExponent i)
  · have fixed : Crypto.Kzg.RootsOfUnity.X86_64.tableOnePool (rootsBase base) ∈ fixedRegions base s :=
      by simp [fixedRegions, Crypto.Kzg.RootsOfUnity.X86_64.fixedRegions]
    exact (c.roots_keep_block fixed (by rfl)).trans c.tableOne
  · have fixed : Crypto.Kzg.FrInverse.X86_64.linkedOne (Crypto.Kzg.RootsOfUnity.X86_64.powerAnchor (rootsBase base)) ∈
        fixedRegions base s := by simp [fixedRegions, Crypto.Kzg.RootsOfUnity.X86_64.fixedRegions]
    exact (c.roots_keep_block fixed (by rfl)).trans c.powerOne

end Crypto.Kzg.Domain.X86_64
