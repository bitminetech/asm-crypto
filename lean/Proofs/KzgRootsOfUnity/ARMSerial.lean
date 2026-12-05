import Proofs.KzgRootsOfUnity.ARMRootValue
import Proofs.KzgRootsOfUnity.ARMLoop
import Proofs.KzgRootsOfUnity.ARMFinish
import Proofs.KzgRootsOfUnity.ARMPlatform

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI runDecoded caller_region_read caller_region_write
  caller_region_contains_offset)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister read64_eq_of_cells writeWords_word)
open Crypto.Kzg.FrMul.ARM64 (modulusRegion)
open Crypto.Kzg.FrInverse.ARM64 (Restoration released nonvolatile_saved)
open Crypto.Kzg.FrInverse.RISCV64 (block_read_same)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

theorem initial_iteration {base : Word} {s t : State} {order : Nat}
    (call : Invocation base s order) (root : RootValue base s t order) (orderBound : 2 ≤ order)
    (machineBound : order ≤ 2 ^ 32) :
    ∃ u, (∃ events, events.length ≤ 284 + Crypto.Kzg.FrPow.ARM64.stepBound ∧
      LinkedExecution (imageAt base) s events u) ∧ LoopInputs base u order 1 ∧ u.sp = locals s ∧ u.readReg64 .x19 = s.readReg64 .x0 ∧
      (∀ p, (savedRegisters s).Contains p → u.mem.cells p = (frameMem s 96).cells p) ∧
      FirstGrants t (oneTableAddress base) ∧
      LinkedExecution (imageAt base) t (Crypto.HMACSHA256.ARM64.decodedEvents setFirst t) u := by
  obtain ⟨rootEvents, rootLen, rootPath⟩ := root.path
  let one := rootOnePool base
  let dest : Region := ⟨t.readReg64 .x19, 32⟩
  have fixed : one ∈ fixedRegions base := by simp [one, fixedRegions]
  have oneValid := call.validFixed _ fixed
  have zeroIndex : 0 < order := by omega
  have destZero : dest = element (s.readReg64 .x0) 0 := by
    change (⟨t.readReg64 .x19, 32⟩ : Region) = ⟨s.readReg64 .x0 + 0#64, 32⟩
    simp [root.outPointer]
  have destValid : dest.Valid := by rw [destZero]; exact element_valid call.destinationValid zeroIndex
  have destIn (p : Word) (hit : dest.Contains p) : (outputRegion (s.readReg64 .x0) order).Contains p := by
    rw [destZero] at hit
    exact element_contains call.destinationValid zeroIndex hit
  have grant : FirstGrants t (oneTableAddress base) := by
    constructor
    · intro i
      apply readable_after rootPath
      exact caller_region_read _ _ oneValid (call.literalRead _ fixed) _ _
        (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)
    · intro i
      rw [writable_after rootPath]
      exact caller_region_write _ _ destValid (fun p hit => call.tableWrite p (destIn p hit)) _ _
        (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)
  have disjoint : dest.Disjoint one := fun p hit => call.outputFixed one fixed p ⟨destIn p hit.1, hit.2⟩
  have constant : readLimbs t.mem (oneTableAddress base) = Crypto.Kzg.FrInverse.oneWords := by
    have same : readLimbs t.mem one.base = readLimbs s.mem one.base :=
      block_read_same one oneValid (by change 32 ≤ 32; decide) (call.fixed_cell rootPath fixed)
    exact same.trans call.tableOneBytes
  have first := first_table root.pc root.live (rootPath.keeps_code (call.loaded .roots (.inl rfl)))
    grant destValid oneValid disjoint constant
  obtain ⟨firstEvents, firstLen, firstPath⟩ := first.path
  let u := runDecoded setFirst t
  have combined := rootPath.append firstPath
  have uStack : u.sp = locals s := first.stack.trans root.stack
  have uTable : u.readReg64 .x19 = s.readReg64 .x0 := first.destination.trans root.outPointer
  have uOrder : u.readReg64 .x20 = BitVec.ofNat 64 order := first.order.trans root.orderReg
  have stored : (readLimbs u.mem (u.readReg64 .x19)).value =
      Crypto.Kzg.FrInverse.radix % Crypto.Kzg.FrSub.modulus := by
    rw [first.destination]
    exact first.value
  let point := pointRegion u
  have pointPlace : point = regionSlice (frameArea s) 192 32 := by
    rw [scratch_argument]
    change (⟨u.sp + 32#64, 32⟩ : Region) = _
    rw [uStack]
  have pointSize : 192 + 32 ≤ (frameArea s).bytes := by change 192 + 32 ≤ 320; decide
  have pointValid : point.Valid := by rw [pointPlace]; exact regionSlice_valid _ _ _ call.frameValid pointSize
  have pointIn (p : Word) (hit : point.Contains p) : (frameArea s).Contains p := by
    rw [pointPlace] at hit
    exact regionSlice_inside _ _ _ call.frameValid pointSize p hit
  have pointSeparate : point.Disjoint (outputRegion (s.readReg64 .x0) order) :=
    fun p h => call.localSeparate p ⟨pointIn p h.1, h.2⟩
  have pointNoWrite (p : Word) (hit : point.Contains p) : u.mem.cells p = t.mem.cells p :=
    first.frame p (fun col => pointSeparate p ⟨hit, destIn p col⟩)
  have pointStable : readLimbs u.mem point.base = readLimbs t.mem point.base :=
    block_read_same point pointValid (by change 32 ≤ 32; decide) pointNoWrite
  let pool := modulusRegion (multiplyBase base)
  have poolFixed : pool ∈ fixedRegions base := by simp [pool, fixedRegions]
  have poolValid := call.validFixed _ poolFixed
  have poolRetained : readLimbs u.mem pool.base = readLimbs s.mem pool.base :=
    block_read_same pool poolValid (by change 32 ≤ 40; decide) (call.fixed_cell combined poolFixed)
  have inverseRetained : u.mem.read64 (pool.base + 32#64) = s.mem.read64 (pool.base + 32#64) := by
    apply read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.fixed_cell combined poolFixed _ (caller_region_contains_offset _ poolValid _
      (by change 32 + i.val < 40; have := i.isLt; omega))
  refine ⟨u, ⟨_, by simp only [List.length_append, firstLen]; omega, combined⟩, ?_, uStack, uTable, ?_, grant, first.canonical⟩
  · refine ⟨first.pc, uOrder, first.index, by decide, by omega, machineBound, first.live,
      combined.keeps_code (call.loaded .roots (.inl rfl)),
      combined.keeps_code (call.loaded .multiply (.inr (.inr (.inr rfl)))),
      by rw [uTable]; exact call.destinationValid, pointValid, poolValid,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, poolRetained.trans call.modulusBytes,
      inverseRetained.trans call.inverseBytes, prefix_one stored⟩
    · intro p h
      rw [uTable] at h
      exact readable_after combined p 1 (call.tableRead p h)
    · intro p h
      rw [uTable] at h
      rw [writable_after combined]
      exact call.tableWrite p h
    · intro p h
      exact readable_after combined p 1 (call.stackRead p (pointIn p h))
    · intro p h
      exact readable_after combined p 1 (call.literalRead _ poolFixed p h)
    · rw [uTable]
      exact pointSeparate
    · rw [uTable]
      exact fun p h => call.outputFixed pool poolFixed p ⟨h.2, h.1⟩
    · change (readLimbs u.mem point.base).value = _
      rw [pointStable, pointPlace, scratch_argument]
      exact root.value
  · intro p h
    have inFrame : (frameArea s).Contains p :=
      regionSlice_inside _ _ _ call.frameValid (by change 224 + 96 ≤ 320; decide) p h
    exact (first.frame p (fun inside => call.localSeparate p ⟨inFrame, destIn p inside⟩)).trans
      (root.saves p h)

theorem epilogue_ready {base : Word} {s t : State} {order : Nat}
    (call : Invocation base s order) {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) s events t) (stack : t.sp = locals s)
    (saves : ∀ p, (savedRegisters s).Contains p → t.mem.cells p = (frameMem s 96).cells p) :
    Restoration s (released t) := by
  have restoredSP : (released t).sp = s.sp - 96#64 := by
    change t.sp + 64#64 = _
    rw [stack, locals, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have savedBase : (savedRegisters s).base = s.sp - 96#64 := by
    unfold savedRegisters
    rw [saved_area]
    rfl
  have room : 224 + 96 ≤ (frameArea s).bytes := by change 224 + 96 ≤ 320; decide
  have saveValid : (savedRegisters s).Valid := regionSlice_valid _ _ _ call.frameValid room
  have read_entry (i : Fin 12) : s.mem.canRead ((savedRegisters s).base + BitVec.ofNat 64 (8 * i.val)) 8 = true :=
    caller_region_read _ _ saveValid
      (fun p h => call.stackRead p (regionSlice_inside _ _ _ call.frameValid room p h)) _ _
      (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  refine ⟨restoredSP, by simp [Arm64.State.spAligned, restoredSP, call.save_grants.saveAligned], ?_, ?_⟩
  · intro i
    change t.mem.canRead ((released t).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [restoredSP, ← savedBase]
    exact readable_after path _ _ (read_entry i)
  · intro i
    change t.mem.read64 ((released t).sp + BitVec.ofNat 64 (8 * i.val)) = _
    rw [restoredSP, ← savedBase]
    have same : t.mem.read64 ((savedRegisters s).base + BitVec.ofNat 64 (8 * i.val)) =
        (frameMem s 96).read64 ((savedRegisters s).base + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact saves _ (caller_region_contains_offset _ saveValid _
        (by change 8 * i.val + j.val < 96; have := i.isLt; have := j.isLt; omega))
    rw [same, savedBase]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)

def stepBound (order : Nat) : Nat := 294 + Crypto.Kzg.FrPow.ARM64.stepBound + 226 * (order - 1)

structure SerialResult (base : Word) (s out : State) (order : Nat) : Prop where
  path : ∃ events, events.length ≤ stepBound order ∧ LinkedExecution (imageAt base) s events out
  pc : out.pc = s.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI s out
  output : Prefix out.mem (s.readReg64 .x0) order order
  frame : ∀ p, ¬(scope base s order).exclusive p → out.mem.cells p = s.mem.cells p

set_option maxRecDepth 8192 in
theorem serial {base : Word} {s : State} {order : Nat} (call : Invocation base s order) :
    ∃ out, SerialResult base s out order := by
  obtain ⟨k, positive, small, rfl⟩ := call.publicOrder
  have orderBound : 2 ≤ 2 ^ k := by
    have bound := Nat.pow_le_pow_right (by decide : 0 < 2) positive
    omega
  have machineBound : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) small
  obtain ⟨g, prepared⟩ := setup call positive small
  obtain ⟨w, root, _⟩ := root_value call prepared
  obtain ⟨initial, ⟨before, beforeCount, beforePath⟩, ready, stack, originalOutput, initialSaves, _, _⟩ :=
    initial_iteration call root orderBound machineBound
  obtain ⟨finish, loop⟩ := run_loop ready
  obtain ⟨loopEvents, repeatCount, repeatPath⟩ := loop.path
  have beforeReturn := beforePath.append repeatPath
  have saved (p : Word) (hit : (savedRegisters s).Contains p) :
      finish.mem.cells p = (frameMem s 96).cells p := by
    have inStack : (frameArea s).Contains p :=
      regionSlice_inside _ _ _ call.frameValid (by change 224 + 96 ≤ 320; decide) p hit
    have notOutput : ¬(outputRegion (initial.readReg64 .x19) (2 ^ k)).Contains p := by
      rw [originalOutput]
      exact fun inside => call.localSeparate p ⟨inStack, inside⟩
    exact (loop.frame p notOutput).trans (initialSaves p hit)
  have returnReady := epilogue_ready call beforeReturn (loop.stack.trans stack) saved
  have result := finish_path returnReady loop.pc loop.live
      (beforeReturn.keeps_code (call.loaded .roots (.inl rfl)))
  obtain ⟨last, lastCount, lastPath⟩ := result.path
  have fullPath := beforeReturn.append lastPath
  have safe := path_preserves_platform fullPath
  refine ⟨_, ⟨_, ?_, fullPath⟩, result.pc, result.live,
    ⟨nonvolatile_saved _ _ result.regs (safe.regs 18#5 rfl), result.stack, safe.vectors, safe.fpsr, safe.threadPointer⟩, ?_, ?_⟩
  · simp only [stepBound, List.length_append, repeatCount, lastCount]
    omega
  · rw [result.memory, ← originalOutput]
    exact loop.written
  · intro p outside
    apply fixed_after fullPath
    cases h : writableByte s.mem p
    · rfl
    · exact (outside (call.permissions.write p h)).elim

end Crypto.Kzg.RootsOfUnity.ARM64
