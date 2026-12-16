import Proofs.KzgExtendedCells.ARMPadRun
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Crypto.Kzg.ExtendedCells.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (BorrowScope Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_write codeLoaded_of_cells codeLoaded_iff)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside read64_eq_of_cells)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same)



theorem roots_entry_registers {base : Word} {s : State} (c : Invocation base s) :
    (rootEntry base s).pc = rootsBase base ∧
    (rootEntry base s).sp = localStack s ∧
    (rootEntry base s).readReg64 .x0 = inputAddress base arm64RootsOrderDelta ∧
    (rootEntry base s).readReg64 .x1 = s.readReg64 .x2 ∧
    (rootEntry base s).readReg64 .x19 = s.readReg64 .x1 ∧
    (rootEntry base s).readReg64 .lr = base + 96#64 ∧
    (rootEntry base s).status = s.status ∧
    (rootEntry base s).mem = (filled s).mem := by
  have h : (filled s).pc = base + 80#64 := c.pad.pc
  refine ⟨rfl,c.pad.stack,?_,?_,?_,?_,c.pad.live.trans c.live.symm,rfl⟩
  all_goals simp (config := {decide := true}) [rootEntry,powerEntry,stagedRoots,h,
    State.readReg64,State.writeReg64,State.setPC,Arm64.RegFile.read,Arm64.RegFile.write,
    Arm64.Reg.x0,Arm64.Reg.x1,Arm64.Reg.x19,Arm64.Reg.x20,Arm64.Reg.lr]
  · rw [BitVec.add_sub_cancel]
  · exact c.pad.copies.roots
  · exact c.pad.copies.vals

theorem Invocation.root_fixed {base : Word} {s : State} (c : Invocation base s)
    {r : Region} (listed : r ∈ Crypto.Kzg.RootsOfUnity.Qualified.ARM64.fixedRegions (rootsBase base) (rootEntry base s)) :
    r ∈ fixedRegions base s :=
  by
    have eq : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.orderArea (rootEntry base s) =
        Crypto.Kzg.RootsOfUnity.Qualified.ARM64.orderArea (rootsReferenceCpu base s) := by
      unfold Crypto.Kzg.RootsOfUnity.Qualified.ARM64.orderArea
      rw [(roots_entry_registers c).2.2.1]
      rfl
    unfold Crypto.Kzg.RootsOfUnity.Qualified.ARM64.fixedRegions at listed
    rw [eq] at listed
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ listed)))))

theorem Invocation.root_fixed_cell {base : Word} {s : State} (c : Invocation base s)
    {r : Region} (listed : r ∈ fixedRegions base s) {p : Word} (hit : r.Contains p) :
    (rootEntry base s).mem.cells p = s.mem.cells p := by
  exact c.pad.fixed _ listed p hit

open Crypto.Kzg.RootsOfUnity.Qualified.ARM64
  (orderArea tableArea frameArea exponentAddress exponentPool rootOne generatorRadix modulusPool
    powerBase fromU64Base multiplyBase rootCode)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem Invocation.root_input_area {base : Word} {s : State} (c : Invocation base s) :
    orderArea (rootEntry base s) = input base arm64RootsOrderDelta := by
  unfold orderArea input
  rw [(roots_entry_registers c).2.2.1]

theorem Invocation.root_output_area {base : Word} {s : State} (c : Invocation base s) :
    tableArea (rootEntry base s) 8192 = table s := by
  unfold tableArea table
  rw [(roots_entry_registers c).2.2.2.1]

theorem Invocation.root_shared_word {base : Word} {s : State} (c : Invocation base s)
    {r : Region} (listed : r ∈ fixedRegions base s) (i : Nat) (fit : i + 8 ≤ r.bytes) :
    (rootEntry base s).mem.read64 (r.base + BitVec.ofNat 64 i) =
      s.mem.read64 (r.base + BitVec.ofNat 64 i) := by
  apply read64_eq_of_cells
  intro j
  apply c.root_fixed_cell listed
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ (c.fixedValid r listed) _ (by have := j.isLt; omega)

theorem Invocation.root_shared_limbs {base : Word} {s : State} (c : Invocation base s)
    {r : Region} (listed : r ∈ fixedRegions base s) (fit : 32 ≤ r.bytes) :
    readLimbs (rootEntry base s).mem r.base = readLimbs s.mem r.base :=
  block_read_same _ (c.fixedValid r listed) fit (fun _ hit => c.root_fixed_cell listed hit)

private theorem roots_code_covers (base : Word) (s : State) (tag : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Code) :
    ∃ r ∈ Crypto.Kzg.RootsOfUnity.Qualified.ARM64.fixedRegions base s,
      r.base = (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt base tag).base ∧ r.bytes = (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt base tag).code.length := by
  cases tag
  · exact ⟨rootCode base, by simp [Crypto.Kzg.RootsOfUnity.Qualified.ARM64.fixedRegions], rfl, by change 252 = (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt 0 .roots).code.length; decide +kernel⟩
  · exact ⟨Crypto.Kzg.FrFromU64.ARM64.codeRegion (fromU64Base base), by simp [Crypto.Kzg.RootsOfUnity.Qualified.ARM64.fixedRegions],
      rfl, by
        simp only [Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt, FrFromU64.ARM64.codeImage, FrFromU64.ARM64.codeRegion,
          Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt]
        decide +kernel⟩
  · exact ⟨Crypto.Kzg.FrPow.ARM64.codeRegion (powerBase base), by simp [Crypto.Kzg.RootsOfUnity.Qualified.ARM64.fixedRegions],
      rfl, by
        simp only [Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt, FrPow.ARM64.powerImage, FrPow.ARM64.codeRegion,
          Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt]
        decide +kernel⟩
  · exact ⟨Crypto.Kzg.FrMul.ARM64.programRegion (multiplyBase base), by simp [Crypto.Kzg.RootsOfUnity.Qualified.ARM64.fixedRegions],
      rfl, by
        simp only [Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt, FrMul.ARM64.program, FrMul.ARM64.programRegion,
          Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt]
        decide +kernel⟩

theorem Invocation.root_code {base : Word} {s : State} (c : Invocation base s)
    (tag : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Code) :
    (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt (rootsBase base) tag).CodeLoaded (rootEntry base s).mem := by
  apply codeLoaded_of_cells (c.code (.roots tag))
  obtain ⟨r, listed, address, bytes⟩ := roots_code_covers (rootsBase base) (rootEntry base s) tag
  intro i inside
  change (rootEntry base s).mem.cells ((Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt (rootsBase base) tag).base + BitVec.ofNat 64 i) =
    s.mem.cells ((Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt (rootsBase base) tag).base + BitVec.ofNat 64 i)
  rw [← address]
  exact c.root_fixed_cell (c.root_fixed listed)
    (caller_region_contains_offset _ (c.fixedValid r (c.root_fixed listed)) i (bytes ▸ inside))

theorem Invocation.root_window_cell {base : Word} {s : State} (c : Invocation base s)
    {p : Word} (outside : ¬(savedArea s).Contains p) (off : ¬(poly s).Contains p) :
    (rootEntry base s).mem.cells p = s.mem.cells p := by
  have away := caller_outside_delta (savedArea s) c.saved_valid p outside
  rw [saved_base] at away
  rw [(roots_entry_registers c).2.2.2.2.2.2.2, c.filled_away p off, frameMem]
  exact writeWords_outside _ _ _ _ _ away

theorem Invocation.lower_stack_avoids_saves {base : Word} {s : State} (c : Invocation base s)
    {p : Word} (lower : (frameArea (rootEntry base s)).Contains p) :
    ¬(savedArea s).Contains p := by
  have area : frameArea (rootEntry base s) = regionSlice (frame s) 0 368 := by
    rw [frame, stackRegion_slice _ _ _ _ (by decide)]
    change (⟨(rootEntry base s).sp - 368#64, 368⟩ : Region) = ⟨s.sp - 464#64, 368⟩
    rw [(roots_entry_registers c).2.1, localStack, BitVec.sub_sub]
    rfl
  rw [area] at lower
  intro upper
  exact Crypto.HMACSHA256.regionSlices_disjoint (frame s) 0 368 368 96 c.frame_valid
    (by decide) (by change 464 ≤ 464; decide) p ⟨lower, upper⟩

private theorem canRead_cell {m n : Memory} {p : Word} (same : m.cells p = n.cells p)
    (ready : n.canRead p 1 = true) : m.canRead p 1 = true := by
  rw [Crypto.ARM64.Imported.canRead_cells_eq m n p 1 (fun i fit => by
    have zero : i = 0 := by omega
    simpa [zero] using same)]
  exact ready

private theorem canWrite_cell {m n : Memory} {p : Word} (same : m.cells p = n.cells p)
    (ready : n.canWrite p 1 = true) : m.canWrite p 1 = true := by
  simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.perm, same] using ready

set_option maxHeartbeats 3500000 in
theorem Invocation.native_roots {base : Word} {s : State} (c : Invocation base s) :
    Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Invocation (rootsBase base) (rootEntry base s) 8192 := by
  have regs := roots_entry_registers c
  have window := c.root_stack_inside regs.2.1
  have align : (base + 96#64).toNat % 4 = 0 := by
    have baseAlign := (codeLoaded_iff.mp (c.code .wrapper)).1
    change base.toNat % 4 = 0 at baseAlign
    rw [BitVec.toNat_add]
    change (base.toNat + 96) % 2 ^ 64 % 4 = 0
    omega
  have width : 368 ≤ (rootEntry base s).sp.toNat := by
    rw [regs.2.1, c.local_width]
    have := c.enoughStack
    omega
  have tableCell : ∀ p, (table s).Contains p → (rootEntry base s).mem.cells p = s.mem.cells p :=
    fun p hit => c.root_window_cell (fun save => c.stackTable p ⟨c.saved_inside p save, hit⟩) (fun q => c.tablePoly p ⟨hit,q⟩)
  have listedOrder : orderArea (rootEntry base s) ∈ fixedRegions base s :=
    c.root_fixed (by simp [Crypto.Kzg.RootsOfUnity.Qualified.ARM64.fixedRegions])
  refine {
    pc := regs.1
    live := regs.2.2.2.2.2.2.1.trans c.live
    validOrder := ⟨13, by decide, by decide, rfl⟩
    orderValue := ?_
    loaded := c.root_code
    stackSpace := width
    stackAlignment := by rw [regs.2.1]; exact c.local_aligned
    linkAlignment := by rw [regs.2.2.2.2.2.1]; exact align
    inputAlignment := by rw [c.root_input_area]; exact c.rootsOrderAlignment
    outputAlignment := by rw [c.root_output_area]; exact c.tableAlign
    sourceAlignment := c.rootsAlign
    destinationValid := by rw [c.root_output_area]; exact c.tableValid
    localSeparate := by rw [c.root_output_area]; exact fun p h => c.stackTable p ⟨window p h.1, h.2⟩
    stackFixed := fun r listed p h => c.stackFixed r (c.root_fixed listed) p ⟨window p h.1, h.2⟩
    outputFixed := by rw [c.root_output_area]; exact fun r listed => c.tableFixed r (c.root_fixed listed)
    validFixed := fun r listed => c.fixedValid r (c.root_fixed listed)
    stackRead := fun p h => canRead_cell (c.root_window_cell (c.lower_stack_avoids_saves h) (fun q => c.stackPoly p ⟨window p h,q⟩)) (c.stackRead p (window p h))
    stackWrite := fun p h => canWrite_cell (c.root_window_cell (c.lower_stack_avoids_saves h) (fun q => c.stackPoly p ⟨window p h,q⟩)) (c.stackWrite p (window p h))
    tableRead := by rw [c.root_output_area]; exact fun p h => canRead_cell (tableCell p h) (c.tableRead p h)
    tableWrite := by rw [c.root_output_area]; exact fun p h => canWrite_cell (tableCell p h) (c.tableWrite p h)
    sharedRead := fun r listed p h =>
      canRead_cell (c.root_fixed_cell (c.root_fixed listed) h) (c.fixedRead r (c.root_fixed listed) p h)
    exponentBytes := ?_
    oneBytes := ?_
    powerOneBytes := ?_
    radixBytes := ?_
    modulusBytes := ?_
    inverseBytes := ?_
  }
  · have cell := c.root_shared_word listedOrder 0 (by change 8 ≤ 8; decide)
    change (rootEntry base s).mem.read64 (orderArea (rootEntry base s)).base = _
    rw [BitVec.add_zero, c.root_input_area] at cell
    rw [c.root_input_area, cell]
    exact c.rootsOrder
  · intro i
    have listed : exponentPool (rootsBase base) ∈ fixedRegions base s :=
      c.root_fixed (by simp [Crypto.Kzg.RootsOfUnity.Qualified.ARM64.fixedRegions])
    exact (c.root_shared_word listed (8 * i.val) (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)).trans
      (c.exponentBytes i)
  · exact (c.root_shared_limbs (c.root_fixed (by simp [Crypto.Kzg.RootsOfUnity.Qualified.ARM64.fixedRegions]))
      (by rfl)).trans c.oneBytes
  · exact (c.root_shared_limbs (c.root_fixed (by simp [Crypto.Kzg.RootsOfUnity.Qualified.ARM64.fixedRegions]))
      (by rfl)).trans c.powerOneBytes
  · exact (congrArg _ (c.root_shared_limbs (c.root_fixed (by simp [Crypto.Kzg.RootsOfUnity.Qualified.ARM64.fixedRegions]))
      (by rfl))).trans c.radixBytes
  · exact (c.root_shared_limbs (c.root_fixed (by simp [Crypto.Kzg.RootsOfUnity.Qualified.ARM64.fixedRegions]))
      (by change 32 ≤ 40; decide)).trans c.modulusBytes
  · exact (c.root_shared_word (c.root_fixed (by simp [Crypto.Kzg.RootsOfUnity.Qualified.ARM64.fixedRegions]))
      32 (by change 40 ≤ 40; decide)).trans c.inverseBytes

end Crypto.Kzg.ExtendedCells.ARM64
