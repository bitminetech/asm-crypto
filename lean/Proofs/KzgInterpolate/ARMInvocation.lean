import Proofs.KzgInterpolate.Reference
import Proofs.KzgFft.ARMRuntime
import Proofs.KzgInterpolate.ARMWrapper
import Proofs.KzgRootsOfUnity.Qualified.ARMEqual
import Proofs.HMACSHA256.RegionSlice
import Proofs.ARM64.ImportedMemoryLocality

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Crypto.Kzg.Interpolate.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (BorrowScope Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_write codeLoaded_of_cells codeLoaded_iff)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside read64_eq_of_cells)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same)


def frame (s : State) := stackRegion s.sp 464
def savedArea (s : State) := regionSlice (frame s) 368 96
def poly (s : State) := Crypto.Kzg.RootsOfUnity.outputRegion (s.readReg64 .x0) 64
def inverseFlag (base : Word) : Region := ⟨inputAddress base arm64InverseDelta,8⟩
def transformBase (base : Word) (delta : Int) := fftBase base + BitVec.ofInt 64 delta
def fftRegions (base : Word) : List Region :=
  let mul := transformBase base Crypto.Kzg.Fft.Image.arm64MulDelta
  [inverseFlag base, ⟨fftBase base,368⟩,
   ⟨transformBase base Crypto.Kzg.Fft.Image.arm64AddDelta,96⟩,
   ⟨transformBase base Crypto.Kzg.Fft.Image.arm64SubDelta,96⟩,
   Crypto.Kzg.FrMul.ARM64.programRegion mul,
   ⟨mul + BitVec.ofNat 64 Crypto.Kzg.FrMul.arm64ModulusOffset,40⟩]

def table (s : State) := Crypto.Kzg.RootsOfUnity.outputRegion (s.readReg64 .x2) 64
def codeRegion (base : Word) : Region := ⟨base, 144⟩
def input (base : Word) (delta : Int) : Region := ⟨inputAddress base delta, 8⟩

def rootsEntry (base : Word) (s : State) : State :=
  ((readyRoots s).writeReg64 .lr (base + 52#64)).setPC (rootsBase base)

private theorem apply_link_registers (s t : State) (pc link order : Word)
    (regs : t.sp = localStack s ∧ t.readReg64 .x0 = order ∧ t.readReg64 .x1 = s.readReg64 .x2 ∧
      t.readReg64 .x19 = s.readReg64 .x0 ∧ t.status = s.status ∧ t.mem = frameMem s 96) :
    let u := (t.writeReg64 .lr link).setPC pc
    u.pc = pc ∧ u.sp = localStack s ∧ u.readReg64 .x0 = order ∧ u.readReg64 .x1 = s.readReg64 .x2 ∧
      u.readReg64 .x19 = s.readReg64 .x0 ∧ u.readReg64 .lr = link ∧ u.status = s.status ∧ u.mem = frameMem s 96 := by
  have kept (i : BitVec 5) (distinct : i ≠ 30#5) :
      ((t.writeReg64 .lr link).setPC pc).readReg64 (.gpr i) = t.readReg64 (.gpr i) :=
    Crypto.Kzg.FrFromU64.ARM64.branch_reg t pc link i distinct
  exact ⟨rfl, regs.1, (kept 0#5 (by decide)).trans regs.2.1, (kept 1#5 (by decide)).trans regs.2.2.1,
    (kept 19#5 (by decide)).trans regs.2.2.2.1, by
      simp [Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
        Arm64.RegFile.read, Arm64.RegFile.write], regs.2.2.2.2.1, regs.2.2.2.2.2⟩

theorem roots_entry_registers (base : Word) (s : State) :
    (rootsEntry base s).pc = rootsBase base ∧
    (rootsEntry base s).sp = localStack s ∧
    (rootsEntry base s).readReg64 .x0 = inputAddress s.pc arm64RootsOrderDelta ∧
    (rootsEntry base s).readReg64 .x1 = s.readReg64 .x2 ∧
    (rootsEntry base s).readReg64 .x19 = s.readReg64 .x0 ∧
    (rootsEntry base s).readReg64 .lr = base + 52#64 ∧
    (rootsEntry base s).status = s.status ∧
    (rootsEntry base s).mem = frameMem s 96 := by
  unfold rootsEntry
  exact apply_link_registers s (readyRoots s) _ _ _ (ready_roots_registers s)

def shiftInput (s : State) : Region := ⟨s.readReg64 .x1,32⟩
def inverseSlot (s : State) : Region := ⟨(table s).base + 2048#64,32⟩

def suffixRegions (base : Word) : List Region :=
  let inv := invertBase base
  let pow := FrInverse.Qualified.ARM64.power inv
  [FrInverse.Qualified.ARM64.codeRegion inv, ⟨FrInverse.Qualified.ARM64.literal inv,32⟩,
   FrPow.ARM64.codeRegion pow, FrPow.ARM64.multiplyRegion pow, FrPow.ARM64.constantsRegion pow,
   FrPow.ARM64.oneRegion pow] ++ ShiftVals.ARM64.fixedRegions (shiftBase base)

def fixedRegions (base : Word) (s : State) : List Region :=
  codeRegion base :: Crypto.KzgBitReversal.ARM64.codeRegion (reversalBase base) ::
  input base arm64ReversalOrderDelta :: input base arm64ReversalStrideDelta ::
  Crypto.Kzg.RootsOfUnity.Qualified.ARM64.fixedRegions (rootsBase base) (rootsEntry base s) ++ (fftRegions base ++
    [shiftInput s, inverseSlot s] ++ suffixRegions base)

def scope (base : Word) (s : State) : BorrowScope where
  shared p := ∃ r ∈ fixedRegions base s, r.Contains p
  exclusive p := (frame s).Contains p ∨ (table s).Contains p ∨ (poly s).Contains p

structure Invocation (base : Word) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  rootsAlign : (rootsBase base).toNat % 8 = 0
  returnAlign : (s.readReg64 .lr).toNat % 4 = 0
  enoughStack : 464 ≤ s.sp.toNat
  stackAlign : s.sp.toNat % 16 = 0
  tableAlign : (s.readReg64 .x2).toNat % 8 = 0
  tableValid : (table s).Valid
  polyValid : (poly s).Valid
  polyAligned : (s.readReg64 .x0).toNat % 8 = 0
  canonicalInput : Crypto.Kzg.Fft.Canonical (poly s) s.mem 64
  stackPoly : (frame s).Disjoint (poly s)
  tablePoly : (table s).Disjoint (poly s)
  polyFixed : ∀ r ∈ fixedRegions base s, (poly s).Disjoint r
  flagAlign : (inverseFlag base).base.toNat % 8 = 0
  flagValue : s.mem.read64 (inverseFlag base).base = 1#64
  polyRead : ∀ p, (poly s).Contains p → s.mem.canRead p 1 = true
  polyWrite : ∀ p, (poly s).Contains p → s.mem.canWrite p 1 = true
  fixedValid : ∀ r ∈ fixedRegions base s, r.Valid
  stackTable : (frame s).Disjoint (table s)
  stackFixed : ∀ r ∈ fixedRegions base s, (frame s).Disjoint r
  tableFixed : ∀ r ∈ fixedRegions base s, (table s).Disjoint r
  stackRead : ∀ p, (frame s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (frame s).Contains p → s.mem.canWrite p 1 = true
  tableRead : ∀ p, (table s).Contains p → s.mem.canRead p 1 = true
  tableWrite : ∀ p, (table s).Contains p → s.mem.canWrite p 1 = true
  fixedRead : ∀ r ∈ fixedRegions base s, ∀ p, r.Contains p → s.mem.canRead p 1 = true
  code : ∀ tag, (imageAt base tag).CodeLoaded s.mem
  rootsOrderAlignment : (input base arm64RootsOrderDelta).base.toNat % 8 = 0
  reversalOrderAlignment : (input base arm64ReversalOrderDelta).base.toNat % 8 = 0
  reversalStrideAlignment : (input base arm64ReversalStrideDelta).base.toNat % 8 = 0
  rootsOrder : s.mem.read64 (input base arm64RootsOrderDelta).base = 64
  reversalOrder : s.mem.read64 (input base arm64ReversalOrderDelta).base = 64
  reversalStride : s.mem.read64 (input base arm64ReversalStrideDelta).base = 32
  exponentBytes : ∀ i : Fin 4,
    s.mem.read64 (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.exponentAddress (rootsBase base) + BitVec.ofNat 64 (8 * i.val)) =
      Crypto.Kzg.FrPow.limb Crypto.Kzg.RootsOfUnity.modulusMinusOne i.val
  oneBytes : readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.rootOne (rootsBase base)).base = Crypto.Kzg.FrInverse.oneWords
  powerOneBytes : readLimbs s.mem (Crypto.Kzg.FrPow.ARM64.oneRegion (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.powerBase (rootsBase base))).base =
    Crypto.Kzg.FrInverse.oneWords
  radixBytes : (readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.generatorRadix (rootsBase base)).base).value = Crypto.Kzg.FrFromU64.radixSquared
  modulusBytes : readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.modulusPool (rootsBase base)).base = Crypto.Kzg.FrSub.modulusWords
  inverseBytes : s.mem.read64 ((Crypto.Kzg.RootsOfUnity.Qualified.ARM64.modulusPool (rootsBase base)).base + 32#64) =
    BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

theorem Invocation.frame_valid {base : Word} {s : State} (c : Invocation base s) :
    (frame s).Valid :=
  stackRegion_valid _ _ c.enoughStack

theorem saved_base (s : State) : (savedArea s).base = localStack s := by
  unfold savedArea frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem Invocation.saved_valid {base : Word} {s : State} (c : Invocation base s) :
    (savedArea s).Valid :=
  regionSlice_valid _ _ _ c.frame_valid (by change 464 ≤ 464; decide)

theorem Invocation.saved_inside {base : Word} {s : State} (c : Invocation base s) :
    ∀ p, (savedArea s).Contains p → (frame s).Contains p :=
  regionSlice_inside _ _ _ c.frame_valid (by change _ ≤ 464; decide)

theorem Invocation.local_width {base : Word} {s : State} (c : Invocation base s) :
    (localStack s).toNat = s.sp.toNat - 96 := by
  rw [localStack, BitVec.toNat_sub_of_le (by have := c.enoughStack; change 96 ≤ s.sp.toNat; omega)]
  rfl

theorem Invocation.local_aligned {base : Word} {s : State} (c : Invocation base s) :
    (localStack s).toNat % 16 = 0 := by
  rw [c.local_width]
  have := c.enoughStack
  have := c.stackAlign
  omega

theorem Invocation.saves {base : Word} {s : State} (c : Invocation base s) : SaveGrants s := by
  have entry : s.spAligned = true := by
    simp [Arm64.State.spAligned, Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask c.stackAlign]
  refine ⟨entry, Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask c.local_aligned, ?_⟩
  intro i
  change s.mem.canWrite (localStack s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  rw [← saved_base]
  exact caller_region_write _ _ c.saved_valid (fun p hit => c.stackWrite p (c.saved_inside p hit)) _ _
    (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)

theorem Invocation.root_stack_inside {base : Word} {s : State} (c : Invocation base s)
    {entry : State} (stack : entry.sp = localStack s) :
    ∀ p, (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.frameArea entry).Contains p → (frame s).Contains p := by
  have area : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.frameArea entry = regionSlice (frame s) 0 368 := by
    rw [frame, stackRegion_slice _ _ _ _ (by decide)]
    change (⟨entry.sp - 368#64, 368⟩ : Region) = ⟨s.sp - 464#64, 368⟩
    rw [stack, localStack, BitVec.sub_sub]
    rfl
  rw [area]
  exact regionSlice_inside _ _ _ c.frame_valid (by change _ ≤ 464; decide)

theorem Invocation.root_fixed {base : Word} {s : State} (_ : Invocation base s)
    {r : Region} (listed : r ∈ Crypto.Kzg.RootsOfUnity.Qualified.ARM64.fixedRegions (rootsBase base) (rootsEntry base s)) :
    r ∈ fixedRegions base s :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ listed))))

theorem Invocation.root_fixed_cell {base : Word} {s : State} (c : Invocation base s)
    {r : Region} (listed : r ∈ fixedRegions base s) {p : Word} (hit : r.Contains p) :
    (rootsEntry base s).mem.cells p = s.mem.cells p := by
  have away := caller_outside_delta (savedArea s) c.saved_valid p
    (fun inside => c.stackFixed r listed p ⟨c.saved_inside p inside, hit⟩)
  rw [saved_base] at away
  rw [(roots_entry_registers base s).2.2.2.2.2.2.2, frameMem]
  exact writeWords_outside _ _ _ _ _ away


open Crypto.Kzg.RootsOfUnity.Qualified.ARM64
  (orderArea tableArea frameArea exponentAddress exponentPool rootOne generatorRadix modulusPool
    powerBase fromU64Base multiplyBase rootCode)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem Invocation.root_input_area {base : Word} {s : State} (c : Invocation base s) :
    orderArea (rootsEntry base s) = input base arm64RootsOrderDelta := by
  unfold orderArea input
  rw [(roots_entry_registers base s).2.2.1, c.pc]

theorem Invocation.root_output_area {base : Word} {s : State} (_ : Invocation base s) :
    tableArea (rootsEntry base s) 64 = table s := by
  unfold tableArea table
  rw [(roots_entry_registers base s).2.2.2.1]

theorem Invocation.root_shared_word {base : Word} {s : State} (c : Invocation base s)
    {r : Region} (listed : r ∈ fixedRegions base s) (i : Nat) (fit : i + 8 ≤ r.bytes) :
    (rootsEntry base s).mem.read64 (r.base + BitVec.ofNat 64 i) =
      s.mem.read64 (r.base + BitVec.ofNat 64 i) := by
  apply read64_eq_of_cells
  intro j
  apply c.root_fixed_cell listed
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ (c.fixedValid r listed) _ (by have := j.isLt; omega)

theorem Invocation.root_shared_limbs {base : Word} {s : State} (c : Invocation base s)
    {r : Region} (listed : r ∈ fixedRegions base s) (fit : 32 ≤ r.bytes) :
    readLimbs (rootsEntry base s).mem r.base = readLimbs s.mem r.base :=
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
    (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt (rootsBase base) tag).CodeLoaded (rootsEntry base s).mem := by
  apply codeLoaded_of_cells (c.code (.roots tag))
  obtain ⟨r, listed, address, bytes⟩ := roots_code_covers (rootsBase base) (rootsEntry base s) tag
  intro i inside
  change (rootsEntry base s).mem.cells ((Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt (rootsBase base) tag).base + BitVec.ofNat 64 i) =
    s.mem.cells ((Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt (rootsBase base) tag).base + BitVec.ofNat 64 i)
  rw [← address]
  exact c.root_fixed_cell (c.root_fixed listed)
    (caller_region_contains_offset _ (c.fixedValid r (c.root_fixed listed)) i (bytes ▸ inside))

theorem Invocation.root_window_cell {base : Word} {s : State} (c : Invocation base s)
    {p : Word} (outside : ¬(savedArea s).Contains p) :
    (rootsEntry base s).mem.cells p = s.mem.cells p := by
  have away := caller_outside_delta (savedArea s) c.saved_valid p outside
  rw [saved_base] at away
  rw [(roots_entry_registers base s).2.2.2.2.2.2.2, frameMem]
  exact writeWords_outside _ _ _ _ _ away

theorem Invocation.lower_stack_avoids_saves {base : Word} {s : State} (c : Invocation base s)
    {p : Word} (lower : (frameArea (rootsEntry base s)).Contains p) :
    ¬(savedArea s).Contains p := by
  have area : frameArea (rootsEntry base s) = regionSlice (frame s) 0 368 := by
    rw [frame, stackRegion_slice _ _ _ _ (by decide)]
    change (⟨(rootsEntry base s).sp - 368#64, 368⟩ : Region) = ⟨s.sp - 464#64, 368⟩
    rw [(roots_entry_registers base s).2.1, localStack, BitVec.sub_sub]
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
    Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Invocation (rootsBase base) (rootsEntry base s) 64 := by
  have regs := roots_entry_registers base s
  have window := c.root_stack_inside regs.2.1
  have align : (base + 52#64).toNat % 4 = 0 := by
    have baseAlign := (codeLoaded_iff.mp (c.code .wrapper)).1
    change base.toNat % 4 = 0 at baseAlign
    rw [BitVec.toNat_add]
    change (base.toNat + 52) % 2 ^ 64 % 4 = 0
    omega
  have width : 368 ≤ (rootsEntry base s).sp.toNat := by
    rw [regs.2.1, c.local_width]
    have := c.enoughStack
    omega
  have tableCell : ∀ p, (table s).Contains p → (rootsEntry base s).mem.cells p = s.mem.cells p :=
    fun p hit => c.root_window_cell (fun save => c.stackTable p ⟨c.saved_inside p save, hit⟩)
  have listedOrder : orderArea (rootsEntry base s) ∈ fixedRegions base s :=
    c.root_fixed (by simp [Crypto.Kzg.RootsOfUnity.Qualified.ARM64.fixedRegions])
  refine {
    pc := regs.1
    live := regs.2.2.2.2.2.2.1.trans c.live
    validOrder := ⟨6, by decide, by decide, rfl⟩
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
    stackRead := fun p h => canRead_cell (c.root_window_cell (c.lower_stack_avoids_saves h)) (c.stackRead p (window p h))
    stackWrite := fun p h => canWrite_cell (c.root_window_cell (c.lower_stack_avoids_saves h)) (c.stackWrite p (window p h))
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
    change (rootsEntry base s).mem.read64 (orderArea (rootsEntry base s)).base = _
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

end Crypto.Kzg.Interpolate.ARM64
