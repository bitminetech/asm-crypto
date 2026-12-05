import Proofs.KzgDomain.ARMInvocation

set_option autoImplicit false

namespace Crypto.Kzg.Domain.ARM64

open Arm64 (Memory State)
open Crypto.Baseline (Region BorrowScope)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta codeLoaded_of_cells
  read8_of_cell SameCellsOn InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside read64_eq_of_cells writeWords_canRead writeWords_canWrite)
open Crypto.Kzg.FrInverse.RISCV64 (block_read_same)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

def rootsEntry (base : Word) (s : State) : State :=
  ((readyRoots s).writeReg64 .lr (base + 0x28#64)).setPC (rootsBase base)

private theorem apply_link_registers (s t : State) (pc link : Word)
    (regs : t.sp = localStack s ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = 4096#64 ∧
      t.readReg64 .x19 = s.readReg64 .x0 ∧ t.status = s.status ∧ t.mem = frameMem s 96) :
    let u := (t.writeReg64 .lr link).setPC pc
    u.pc = pc ∧ u.sp = localStack s ∧ u.readReg64 .x0 = s.readReg64 .x0 ∧ u.readReg64 .x1 = 4096#64 ∧
      u.readReg64 .x19 = s.readReg64 .x0 ∧ u.readReg64 .lr = link ∧ u.status = s.status ∧ u.mem = frameMem s 96 := by
  have kept (i : BitVec 5) (distinct : i ≠ 30#5) :
      ((t.writeReg64 .lr link).setPC pc).readReg64 (.gpr i) = t.readReg64 (.gpr i) :=
    Crypto.Kzg.FrFromU64.ARM64.branch_reg t pc link i distinct
  exact ⟨rfl, regs.1, (kept 0#5 (by decide)).trans regs.2.1, (kept 1#5 (by decide)).trans regs.2.2.1,
    (kept 19#5 (by decide)).trans regs.2.2.2.1, by
      simp [Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read,
        Arm64.RegFile.write], regs.2.2.2.2.1, regs.2.2.2.2.2⟩

theorem roots_entry_registers (base : Word) (s : State) :
    (rootsEntry base s).pc = rootsBase base ∧ (rootsEntry base s).sp = localStack s ∧
      (rootsEntry base s).readReg64 .x0 = s.readReg64 .x0 ∧
      (rootsEntry base s).readReg64 .x1 = 4096#64 ∧
      (rootsEntry base s).readReg64 .x19 = s.readReg64 .x0 ∧
      (rootsEntry base s).readReg64 .lr = base + 0x28#64 ∧
      (rootsEntry base s).status = s.status ∧ (rootsEntry base s).mem = frameMem s 96 := by
  unfold rootsEntry
  exact apply_link_registers s (readyRoots s) _ _ (ready_roots_registers s)

def rootsScope (base : Word) (s : State) := Crypto.Kzg.RootsOfUnity.ARM64.scope (rootsBase base) (rootsEntry base s) 4096

noncomputable def viewedRoots (base : Word) (s : State) :=
  borrowedState (rootsScope base s) (rootsEntry base s)

theorem Invocation.saved_valid {base : Word} {s : State} (c : Invocation base s) : (savedArea s).Valid :=
  regionSlice_valid _ _ _ c.frame_valid (by change 320 + 96 ≤ 416; decide)

theorem Invocation.saved_inside {base : Word} {s : State} (c : Invocation base s) :
    ∀ p, (savedArea s).Contains p → (frame s).Contains p :=
  regionSlice_inside _ _ _ c.frame_valid (by change 320 + 96 ≤ 416; decide)

theorem Invocation.root_stack_inside {base : Word} {s : State} (c : Invocation base s) :
    ∀ p, (Crypto.Kzg.RootsOfUnity.ARM64.frameArea (rootsEntry base s)).Contains p → (frame s).Contains p := by
  rw [roots_stack (roots_entry_registers base s).2.1]
  exact regionSlice_inside _ _ _ c.frame_valid (by change 0 + 320 ≤ 416; decide)

theorem Invocation.roots_fixed {base : Word} {s : State} (c : Invocation base s)
    {r : Region} (listed : r ∈ Crypto.Kzg.RootsOfUnity.ARM64.fixedRegions (rootsBase base)) :
    r ∈ fixedRegions base :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ listed)

private theorem Invocation.words_keep {base : Word} {s : State} (c : Invocation base s)
    (p : Word) (outside : ¬(savedArea s).Contains p) :
    (rootsEntry base s).mem.cells p = s.mem.cells p := by
  rw [(roots_entry_registers base s).2.2.2.2.2.2.2, frameMem]
  have away := caller_outside_delta (savedArea s) c.saved_valid p outside
  rw [saved_base] at away
  exact writeWords_outside _ _ _ _ _ away

theorem Invocation.roots_table {base : Word} {s : State} (_ : Invocation base s) :
    Crypto.Kzg.RootsOfUnity.outputRegion ((rootsEntry base s).readReg64 .x0) 4096 = table s := by
  rw [(roots_entry_registers base s).2.2.1]
  rfl

theorem Invocation.root_shared_ro {base : Word} {s : State} (c : Invocation base s) :
    ∀ p, (rootsScope base s).protected p → ¬(rootsScope base s).exclusive p →
      (((rootsEntry base s).mem.perm p).w && !((rootsEntry base s).mem.perm p).x) = false := by
  intro p inside outside
  rcases inside with ⟨region, listed, hit⟩ | h
  · have parentFixed := c.roots_fixed listed
    have same := c.words_keep p (fun saved => c.stackFixed region parentFixed p ⟨c.saved_inside p saved, hit⟩)
    have permissions : (rootsEntry base s).mem.perm p = s.mem.perm p := by simp only [Memory.perm, same]
    rw [permissions]
    cases writ : ((s.mem.perm p).w && !(s.mem.perm p).x)
    · rfl
    · rcases c.permissions.write p writ with stack | table
      · exact (c.stackFixed region parentFixed p ⟨stack, hit⟩).elim
      · exact (c.tableFixed region parentFixed p ⟨table, hit⟩).elim
  · exact (outside h).elim

theorem Invocation.root_view_agrees {base : Word} {s : State} (c : Invocation base s) :
    SameCellsOn (rootsScope base s).protected (viewedRoots base s).mem (rootsEntry base s).mem :=
  borrowed_cells _ c.root_shared_ro

theorem Invocation.root_fixed_agrees {base : Word} {s : State} (c : Invocation base s)
    {r : Region} (listed : r ∈ Crypto.Kzg.RootsOfUnity.ARM64.fixedRegions (rootsBase base)) :
    ∀ p, r.Contains p → (viewedRoots base s).mem.cells p = s.mem.cells p := by
  intro p hit
  refine (c.root_view_agrees p (.inl ⟨r, listed, hit⟩)).trans (c.words_keep p ?_)
  exact fun touched => c.stackFixed r (c.roots_fixed listed) p ⟨c.saved_inside p touched, hit⟩

theorem Invocation.root_fixed_word {base : Word} {s : State} (c : Invocation base s)
    {r : Region} (listed : r ∈ Crypto.Kzg.RootsOfUnity.ARM64.fixedRegions (rootsBase base))
    (off : Nat) (fits : off + 8 ≤ r.bytes) :
    (viewedRoots base s).mem.read64 (r.base + BitVec.ofNat 64 off) = s.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact c.root_fixed_agrees listed _ (caller_region_contains_offset _ (c.fixedValid _ (c.roots_fixed listed))
    _ (by have := i.isLt; omega))

theorem read_byte_of_cell {m n : Memory} {p : Word} (same : m.cells p = n.cells p) :
    m.canRead p 1 = n.canRead p 1 := by
  simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Memory.perm, Memory.isLazyFree, same]

theorem write_byte_of_cell {m n : Memory} {p : Word} (same : m.cells p = n.cells p) :
    m.canWrite p 1 = n.canWrite p 1 := by
  simp [Memory.canWrite, Memory.allPerm, Memory.perm, same]

theorem Invocation.root_view_read {base : Word} {s : State} (c : Invocation base s) {p : Word}
    (held : (rootsScope base s).protected p) (ready : s.mem.canRead p 1 = true) :
    (viewedRoots base s).mem.canRead p 1 = true := by
  rw [read_byte_of_cell (c.root_view_agrees p held), (roots_entry_registers base s).2.2.2.2.2.2.2, frameMem]
  exact writeWords_canRead _ _ _ _ _ _ ready

theorem Invocation.root_view_write {base : Word} {s : State} (c : Invocation base s) {p : Word}
    (held : (rootsScope base s).exclusive p) (ready : s.mem.canWrite p 1 = true) :
    (viewedRoots base s).mem.canWrite p 1 = true := by
  rw [write_byte_of_cell (c.root_view_agrees p (.inr held)), (roots_entry_registers base s).2.2.2.2.2.2.2, frameMem]
  exact (writeWords_canWrite _ _ _ _ _ _).trans ready

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem region_of_roots_image (base : Word) (tag : Crypto.Kzg.RootsOfUnity.ARM64.Code)
    (needed : tag = .roots ∨ tag = .fromU64 ∨ tag = .power ∨ tag = .multiply) :
    (⟨(imageAt base (.roots tag)).base, (imageAt base (.roots tag)).code.length⟩ : Region) ∈
      Crypto.Kzg.RootsOfUnity.ARM64.fixedRegions (rootsBase base) := by
  rcases needed with rfl | rfl | rfl | rfl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · have same : (⟨(imageAt base (.roots .power)).base, (imageAt base (.roots .power)).code.length⟩ : Region) =
        Crypto.Kzg.FrInverse.ARM64.powerCode (Crypto.Kzg.RootsOfUnity.ARM64.powerAnchor (rootsBase base)) := by
      unfold Crypto.Kzg.FrInverse.ARM64.powerCode
      rw [Crypto.Kzg.RootsOfUnity.ARM64.exact_power]
      rfl
    rw [same]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem Invocation.root_loaded {base : Word} {s : State} (c : Invocation base s)
    (tag : Crypto.Kzg.RootsOfUnity.ARM64.Code)
    (needed : tag = .roots ∨ tag = .fromU64 ∨ tag = .power ∨ tag = .multiply) :
    (imageAt base (.roots tag)).CodeLoaded (viewedRoots base s).mem := by
  apply codeLoaded_of_cells (c.rootsCode tag needed)
  intro i inside
  apply c.root_fixed_agrees (region_of_roots_image base tag needed)
  exact caller_region_contains_offset _ (c.fixedValid _ (c.roots_fixed (region_of_roots_image base tag needed))) i inside

private theorem Invocation.root_fixed_limbs {base : Word} {s : State} (c : Invocation base s)
    {r : Region} (listed : r ∈ Crypto.Kzg.RootsOfUnity.ARM64.fixedRegions (rootsBase base))
    (fits : 32 ≤ r.bytes) :
    readLimbs (viewedRoots base s).mem r.base = readLimbs s.mem r.base :=
  block_read_same _ (c.fixedValid _ (c.roots_fixed listed)) fits (c.root_fixed_agrees listed)

set_option maxHeartbeats 2700000 in
theorem Invocation.native_roots {base : Word} {s : State} (c : Invocation base s) :
    Crypto.Kzg.RootsOfUnity.ARM64.Invocation (rootsBase base) (viewedRoots base s) 4096 := by
  have registers := roots_entry_registers base s
  have area : Crypto.Kzg.RootsOfUnity.ARM64.frameArea (viewedRoots base s) = regionSlice (frame s) 0 320 :=
    roots_stack registers.2.1
  have reserved : ∀ p, (Crypto.Kzg.RootsOfUnity.ARM64.frameArea (viewedRoots base s)).Contains p → (frame s).Contains p :=
    c.root_stack_inside
  have output : Crypto.Kzg.RootsOfUnity.outputRegion ((viewedRoots base s).readReg64 .x0) 4096 = table s := c.roots_table
  have width : 320 ≤ (viewedRoots base s).sp.toNat := by
    change 320 ≤ (rootsEntry base s).sp.toNat
    rw [registers.2.1, localStack, BitVec.toNat_sub_of_le (by change 96 ≤ s.sp.toNat; have := c.enoughStack; omega)]
    change 320 ≤ s.sp.toNat - 96
    have := c.enoughStack
    omega
  have atN : (viewedRoots base s).readReg64 .x0 = s.readReg64 .x0 := registers.2.2.1
  have alignLink : (base + 0x28#64).toNat % 4 = 0 := by
    have baseAlign := (Crypto.ARM64.Imported.codeLoaded_iff.mp c.domainCode).1
    change base.toNat % 4 = 0 at baseAlign
    rw [BitVec.toNat_add]
    change (base.toNat + 40) % 2 ^ 64 % 4 = 0
    omega
  refine {
    pc := registers.1, live := registers.2.2.2.2.2.2.1.trans c.live
    publicOrder := ⟨12, by decide, by decide, rfl⟩, input := registers.2.2.2.1
    loaded := c.root_loaded
    enoughStack := width
    stackAlignment := show (localStack s).toNat % 16 = 0 from local_aligned c
    linkAlignment := ?_
    outputAlignment := ?_
    sourceAlignment := c.rootsAlign
    destinationValid := output.symm ▸ c.tableValid
    localSeparate := ?_
    stackFixed := fun r listed p h => c.stackFixed r (c.roots_fixed listed) p ⟨reserved p h.1, h.2⟩
    outputFixed := ?_
    validFixed := fun r listed => c.fixedValid r (c.roots_fixed listed)
    stackRead := fun p inside => c.root_view_read (.inr (.inl inside)) (c.stackRead p (reserved p inside))
    stackWrite := fun p inside => c.root_view_write (.inl inside) (c.stackWrite p (reserved p inside))
    tableRead := ?_
    tableWrite := ?_
    literalRead := fun r listed p inside => c.root_view_read (.inl ⟨r, listed, inside⟩)
      (c.fixedRead r (c.roots_fixed listed) p inside)
    exponentBytes := ?_
    tableOneBytes := ?_
    powerOneBytes := ?_
    radixBytes := ?_
    modulusBytes := ?_
    inverseBytes := ?_
    permissions := borrowed_permissions (rootsScope base s) (rootsEntry base s).mem
  }
  · rw [show (viewedRoots base s).readReg64 .lr = base + 0x28#64 from registers.2.2.2.2.2.1]
    exact alignLink
  · rw [atN]; exact c.tableAlign
  · rw [output]; exact fun p h => c.stackTable p ⟨reserved p h.1, h.2⟩
  · rw [output]; exact fun r listed => c.tableFixed r (c.roots_fixed listed)
  · intro p inside
    apply c.root_view_read (.inr (.inr inside))
    exact c.tableRead p (output ▸ inside)
  · intro p inside
    apply c.root_view_write (.inr inside)
    exact c.tableWrite p (output ▸ inside)
  · intro i
    have listed : Crypto.Kzg.RootsOfUnity.ARM64.exponentPool (rootsBase base) ∈
        Crypto.Kzg.RootsOfUnity.ARM64.fixedRegions (rootsBase base) := by simp [Crypto.Kzg.RootsOfUnity.ARM64.fixedRegions]
    exact (c.root_fixed_word listed (8 * i.val) (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)).trans
      (c.exponentBytes i)
  · have listed : Crypto.Kzg.RootsOfUnity.ARM64.rootOnePool (rootsBase base) ∈
        Crypto.Kzg.RootsOfUnity.ARM64.fixedRegions (rootsBase base) := by simp [Crypto.Kzg.RootsOfUnity.ARM64.fixedRegions]
    exact (c.root_fixed_limbs listed (by rfl)).trans c.oneBytes
  · exact (c.root_fixed_limbs (by simp [Crypto.Kzg.RootsOfUnity.ARM64.fixedRegions]) (by rfl)).trans c.powerOneBytes
  · exact (congrArg _ (c.root_fixed_limbs (by simp [Crypto.Kzg.RootsOfUnity.ARM64.fixedRegions]) (by rfl))).trans c.radixBytes
  · exact (c.root_fixed_limbs (by simp [Crypto.Kzg.RootsOfUnity.ARM64.fixedRegions]) (by change 32 ≤ 40; decide)).trans c.modulusBytes
  · exact (c.root_fixed_word (by simp [Crypto.Kzg.RootsOfUnity.ARM64.fixedRegions]) 32 (by change 32 + 8 ≤ 40; decide)).trans c.inverseBytes

end Crypto.Kzg.Domain.ARM64
