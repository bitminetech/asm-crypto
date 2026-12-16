import Proofs.KzgEvalToCoeff.ARMRootsRun

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.EvalToCoeff.ARM64

open Arm64 (State Memory)
open Crypto.Baseline
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation SameCellsOn observedAccessEvent
  projection_read64 caller_region_contains_offset codeLoaded_of_cells)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule Operation PureOperation)
open Crypto.HMACSHA256.ARM64 (savedRegister read64_eq_of_cells)
open Crypto.KzgBitReversal (arena)
open Crypto.KzgBitReversal.ARM64 (inputRegion)

def reversalEntry (base : Word) (s : State) : State :=
  ((readyReversal s).writeReg64 .lr (base + 68#64)).setPC (reversalBase base)

theorem reversal_entry_registers {base : Word} {s : State} (pc : s.pc = base + 52#64) :
    (reversalEntry base s).pc = reversalBase base ∧
    (reversalEntry base s).sp = s.sp ∧
    (reversalEntry base s).readReg64 .x0 = s.readReg64 .x19 ∧
    (reversalEntry base s).readReg64 .x1 = inputAddress base arm64ReversalOrderDelta ∧
    (reversalEntry base s).readReg64 .x2 = inputAddress base arm64ReversalStrideDelta ∧
    (reversalEntry base s).readReg64 .lr = base + 68#64 ∧
    (reversalEntry base s).status = s.status ∧ (reversalEntry base s).mem = s.mem := by
  have rs := ready_reversal_registers s
  have reducePC : s.pc - 52#64 = base := by rw [pc, BitVec.add_sub_cancel]
  rw [reducePC] at rs
  let t := readyReversal s
  have kept (i : BitVec 5) (distinct : i ≠ 30#5) :
      (reversalEntry base s).readReg64 (.gpr i) = t.readReg64 (.gpr i) :=
    Crypto.Kzg.FrFromU64.ARM64.branch_reg t _ _ i distinct
  exact ⟨rfl, rs.1, (kept 0#5 (by decide)).trans rs.2.1, (kept 1#5 (by decide)).trans rs.2.2.1,
    (kept 2#5 (by decide)).trans rs.2.2.2.1, by
      simp [reversalEntry, Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
        Arm64.RegFile.read, Arm64.RegFile.write],
    rs.2.2.2.2.1, rs.2.2.2.2.2⟩

theorem Invocation.reversalCodeListed {base : Word} {s : State} (_ : Invocation base s) :
    Crypto.KzgBitReversal.ARM64.codeRegion (reversalBase base) ∈ fixedRegions base s :=
  List.mem_cons_of_mem _ List.mem_cons_self

theorem Invocation.reversalOrderListed {base : Word} {s : State} (_ : Invocation base s) :
    input base arm64ReversalOrderDelta ∈ fixedRegions base s :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem Invocation.reversalStrideListed {base : Word} {s : State} (_ : Invocation base s) :
    input base arm64ReversalStrideDelta ∈ fixedRegions base s :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem RootsRun.fixed {base : Word} {s start mid : State} {c : Invocation base s}
    {env : Environment base s} {tick : Nat} {events : List InstructionObservation}
    (run : RootsRun (start := start) c env tick events mid)
    {r : Region} (listed : r ∈ fixedRegions base s) {p : Word} (inside : r.Contains p) :
    mid.mem.cells p = s.mem.cells p := by
  refine (run.cells p (.inl ⟨r, listed, inside⟩) ?_).trans (c.root_fixed_cell listed inside)
  rintro (stack | output)
  · exact c.stackFixed r listed p ⟨c.root_stack_inside (roots_entry_registers base s).2.1 p stack, inside⟩
  · exact c.tableFixed r listed p ⟨c.root_output_area ▸ output, inside⟩

set_option maxHeartbeats 2000000 in
theorem reversal_wrapper_owned {base : Word} {s : State} (c : Invocation base s)
    (sp : Word) : ∀ e ∈ reversalWrapperTrace base sp, CallAccess (scope base s) (observedAccessEvent e) := by
  intro e member
  have code (offset : Nat) (fit : offset + 4 ≤ 116) (p : Word)
      (hit : (observedAccessEvent ⟨base + BitVec.ofNat 64 offset, e.nextPC, sp, sp, []⟩).reads p) :
      (scope base s).protected p := by
    obtain ⟨i, hi, rfl⟩ : ∃ i, i < 4 ∧ p = base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i := by
      rcases hit with hit | ⟨a, hx, _⟩
      · exact hit
      · contradiction
    have listed : codeRegion base ∈ fixedRegions base s := List.mem_cons_self
    refine .inl ⟨_, listed, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.fixedValid _ listed) _ (by change offset + i < 116; omega)
  simp only [reversalWrapperTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨code 52 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 56 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 60 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 64 (by decide), by simp [observedAccessEvent], fun _ h => h.elim, fun _ h => h.elim⟩

structure ReversalWrapper {base : Word} {s mid : State} (c : Invocation base s)
    (env : Environment base s) (tick : Nat) (events : List InstructionObservation) (out : State) : Prop where
  run : LinkedSchedule (imageAt base) env tick mid events out
  trace : events = reversalWrapperTrace base mid.sp
  cpu : CPUProjection (reversalEntry base mid) = CPUProjection out
  cells : SameCellsOn (scope base s).protected mid.mem out.mem
  accesses : ∀ e ∈ events, CallAccess (scope base s) (observedAccessEvent e)

theorem RootsRun.reversal_wrapper {base : Word} {s start mid : State} {c : Invocation base s}
    {env : Environment base s} {tick : Nat} {events : List InstructionObservation}
    (roots : RootsRun (start := start) c env tick events mid) :
    ∃ out obs, ReversalWrapper (mid := mid) c env (tick + events.length) obs out := by
  have loaded : (imageAt base .wrapper).CodeLoaded mid.mem := by
    apply codeLoaded_of_cells (c.code .wrapper)
    intro i inside
    have listed : codeRegion base ∈ fixedRegions base s := List.mem_cons_self
    exact roots.fixed listed (caller_region_contains_offset _ (c.fixedValid _ listed) i inside)
  obtain ⟨obs, _, serial, trace⟩ := reversal_path roots.pc loaded roots.live
  have seen := trace.trans (reversal_trace_exact roots.pc)
  have owned : ∀ e ∈ obs, CallAccess (scope base s) (observedAccessEvent e) :=
    seen.symm ▸ reversal_wrapper_owned c mid.sp
  change LinkedExecution (imageAt base) mid obs (reversalEntry base mid) at serial
  obtain ⟨out, run, cpu, cells⟩ :=
    serial.scheduled_owned env owned (tick + events.length) mid rfl (fun _ _ => rfl)
  rw [(reversal_entry_registers roots.pc).2.2.2.2.2.2.2] at cells
  exact ⟨out, obs, run, seen, cpu, cells, owned⟩

theorem RootsRun.poly_cells {base : Word} {s start mid : State} {c : Invocation base s}
    {env : Environment base s} {tick : Nat} {events : List InstructionObservation}
    (run : RootsRun (start := start) c env tick events mid)
    {p : Word} (hit : (poly s).Contains p) : mid.mem.cells p = s.mem.cells p := by
  refine (run.cells p (.inr (.inr (.inr hit))) ?_).trans
    (c.root_window_cell (fun save => c.stackPoly p ⟨c.saved_inside p save,hit⟩))
  rintro (stack | output)
  · exact c.stackPoly p ⟨c.root_stack_inside (roots_entry_registers base s).2.1 p stack,hit⟩
  · exact c.tablePoly p ⟨c.root_output_area ▸ output,hit⟩

structure ReversalAdmission (base : Word) (initial actual : State) where
  call : Crypto.KzgBitReversal.ARM64.Invocation (reversalBase base)
  cpu : call.cpu = actual
  bits : call.bits = 12
  stride : call.stride = 32
  array : call.array = poly initial
  frame : ∀ p, call.borrow.shared p → (scope base initial).shared p

set_option maxHeartbeats 4000000 in
theorem RootsRun.admit_reversal {base : Word} {s start mid actual : State} {c : Invocation base s}
    {env : Environment base s} {tick : Nat} {events obs : List InstructionObservation}
    (roots : RootsRun (start := start) c env tick events mid)
    (wrapper : ReversalWrapper (mid := mid) c env (tick + events.length) obs actual) :
    Nonempty (ReversalAdmission base s actual) := by
  have regs := reversal_entry_registers roots.pc
  have actualReg (r : Arm64.Reg) :
      actual.readReg64 r = (reversalEntry base mid).readReg64 r := by
    simpa only [projection_read64] using (congrArg (·.readReg64 r) wrapper.cpu).symm
  have pc := (congrArg State.pc wrapper.cpu).symm.trans regs.1
  have sp := (congrArg State.sp wrapper.cpu).symm.trans (regs.2.1.trans roots.stack)
  have destination : actual.readReg64 .x0 = s.readReg64 .x0 :=
    (actualReg _).trans (regs.2.2.1.trans
      ((roots.saved ⟨2, by decide⟩).trans (roots_entry_registers base s).2.2.2.2.1))
  have order := (actualReg .x1).trans regs.2.2.2.1
  have stride := (actualReg .x2).trans regs.2.2.2.2.1
  have link := (actualReg .lr).trans regs.2.2.2.2.2.1
  have running := (congrArg State.status wrapper.cpu).symm.trans (regs.2.2.2.2.2.2.1.trans roots.live)
  have fixed {r : Region} (listed : r ∈ fixedRegions base s) {p : Word} (hit : r.Contains p) :
      actual.mem.cells p = s.mem.cells p :=
    (wrapper.cells p (.inl ⟨r, listed, hit⟩)).symm.trans (roots.fixed listed hit)
  have fixedWord (delta : Int) (listed : input base delta ∈ fixedRegions base s) :
      actual.mem.read64 (input base delta).base = s.mem.read64 (input base delta).base :=
    read64_eq_of_cells _ (fun i => fixed listed
      (caller_region_contains_offset _ (c.fixedValid _ listed) i.val i.isLt))
  have codeListed := c.reversalCodeListed
  have loaded : (Crypto.KzgBitReversal.ARM64.image (reversalBase base)).CodeLoaded actual.mem := by
    apply codeLoaded_of_cells (c.code .reversal)
    intro i inside
    exact fixed codeListed (caller_region_contains_offset _ (c.fixedValid _ codeListed) i inside)
  have retAlign : (actual.readReg64 .lr).toNat % 4 = 0 := by
    have baseAlign := (Crypto.ARM64.Imported.codeLoaded_iff.mp (c.code .wrapper)).1
    change base.toNat % 4 = 0 at baseAlign
    rw [link, BitVec.toNat_add]
    change (base.toNat + 68) % 2 ^ 64 % 4 = 0
    omega
  have tableEq : arena (actual.readReg64 .x0) 12 32 = poly s := by rw [destination]; rfl
  have constListed (r : Arm64.Reg) (which : r ∈ [Arm64.Reg.x1, Arm64.Reg.x2]) :
      inputRegion (actual.readReg64 r) ∈ fixedRegions base s := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl
    · rw [order]; exact c.reversalOrderListed
    · rw [stride]; exact c.reversalStrideListed
  let call : Crypto.KzgBitReversal.ARM64.Invocation (reversalBase base) := {
    cpu := actual
    pc := pc
    live := running
    imageLoaded := loaded
    codeValid := c.fixedValid _ codeListed
    stackAligned := sp.symm ▸ c.local_aligned
    returnAligned := retAlign
    bits := 12
    bitsPositive := by decide
    bitsFit := by decide
    stride := 32
    multiple := by decide
    inputValid := fun r which => c.fixedValid _ (constListed r which)
    inputAligned := by
      intro r which
      simp only [List.mem_cons, List.not_mem_nil, or_false] at which
      rcases which with rfl | rfl
      · rw [order]; exact c.reversalOrderAlignment
      · rw [stride]; exact c.reversalStrideAlignment
    inputRead := by
      intro r which p hit
      rw [Crypto.ARM64.Imported.canRead_cells_eq actual.mem s.mem p 1 (fun i fit => by
        have zero : i = 0 := by omega
        simpa [zero] using fixed (constListed r which) hit)]
      exact c.fixedRead _ (constListed r which) p hit
    lengthArg := by rw [order]; exact (fixedWord _ c.reversalOrderListed).trans c.reversalOrder
    sizeArg := by rw [stride]; exact (fixedWord _ c.reversalStrideListed).trans c.reversalStride
    extent := tableEq.symm ▸ c.polyValid
    arrayAligned := fun _ => destination.symm ▸ c.polyAligned
    arrayCode := tableEq.symm ▸ c.polyFixed _ codeListed
    arrayInputs := fun r which => tableEq.symm ▸ c.polyFixed _ (constListed r which)
    readable := by
      intro p hit
      rw [tableEq] at hit
      have cell := (wrapper.cells p (.inr (.inr (.inr hit)))).symm
      rw [Crypto.ARM64.Imported.canRead_cells_eq actual.mem s.mem p 1 (fun i fit => by
        have zero : i = 0 := by omega
        simpa [zero] using cell.trans (roots.poly_cells hit))]
      exact c.polyRead p hit
    writable := by
      intro p hit
      rw [tableEq] at hit
      have cell := (wrapper.cells p (.inr (.inr (.inr hit)))).symm
      simpa only [Memory.canWrite, Memory.allPerm, Memory.perm, cell.trans (roots.poly_cells hit)] using c.polyWrite p hit
  }
  refine ⟨⟨call, rfl, rfl, rfl, tableEq, ?_⟩⟩
  intro p h
  rcases h with code | orderHit | strideHit
  · exact ⟨_, codeListed, code⟩
  · exact ⟨_, constListed .x1 (by simp), orderHit⟩
  · exact ⟨_, constListed .x2 (by simp), strideHit⟩

end Crypto.Kzg.EvalToCoeff.ARM64
