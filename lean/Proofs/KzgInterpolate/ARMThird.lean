import Proofs.KzgInterpolate.ARMData

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.Interpolate.ARM64

open Arm64 (State Memory)
open Crypto.Baseline
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation SameCellsOn observedAccessEvent
  projection_read64 caller_region_contains_offset codeLoaded_of_cells)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule Operation PureOperation)
open Crypto.HMACSHA256.ARM64 (savedRegister read64_eq_of_cells)
open Crypto.KzgBitReversal (arena)
open Crypto.KzgBitReversal.ARM64 (inputRegion)


def fftEntry (base : Word) (s : State) : State :=
  ((readyFft s).writeReg64 .lr (base + 88#64)).setPC (fftBase base)

private theorem set_args (s : State) (n flag : Word) :
    let t := ((((s.writeReg64 .x0 (s.readReg64 .x19)).writeReg64 .x1 n).writeReg64
      .x2 (s.readReg64 .x20)).writeReg64 .x3 flag).setPC (s.pc + 16#64)
    t.sp = s.sp ∧ t.readReg64 .x0 = s.readReg64 .x19 ∧
    t.readReg64 .x1 = n ∧ t.readReg64 .x2 = s.readReg64 .x20 ∧
    t.readReg64 .x3 = flag ∧ t.status = s.status ∧ t.mem = s.mem := by
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩
  all_goals simp [State.writeReg64, State.readReg64, State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2,
    Arm64.Reg.x3, Arm64.Reg.x19, Arm64.Reg.x20]

theorem ready_fft_registers (s : State) :
    (readyFft s).sp = s.sp ∧ (readyFft s).readReg64 .x0 = s.readReg64 .x19 ∧
    (readyFft s).readReg64 .x1 = inputAddress (s.pc - 68#64) arm64ReversalOrderDelta ∧
    (readyFft s).readReg64 .x2 = s.readReg64 .x20 ∧
    (readyFft s).readReg64 .x3 = inputAddress (s.pc - 68#64) arm64InverseDelta ∧
    (readyFft s).status = s.status ∧ (readyFft s).mem = s.mem := by
  exact set_args s _ _

private theorem connect (s t : State) (pc link n flag : Word)
    (rs : t.sp = s.sp ∧ t.readReg64 .x0 = s.readReg64 .x19 ∧
    t.readReg64 .x1 = n ∧ t.readReg64 .x2 = s.readReg64 .x20 ∧
    t.readReg64 .x3 = flag ∧ t.status = s.status ∧ t.mem = s.mem) :
    let u := (t.writeReg64 .lr link).setPC pc
    u.pc = pc ∧ u.sp = s.sp ∧ u.readReg64 .x0 = s.readReg64 .x19 ∧
    u.readReg64 .x1 = n ∧ u.readReg64 .x2 = s.readReg64 .x20 ∧
    u.readReg64 .x3 = flag ∧ u.readReg64 .lr = link ∧ u.status = s.status ∧ u.mem = s.mem := by
  have kept (i : BitVec 5) (distinct : i ≠ 30#5) :
      ((t.writeReg64 .lr link).setPC pc).readReg64 (.gpr i) = t.readReg64 (.gpr i) :=
    Crypto.Kzg.FrFromU64.ARM64.branch_reg t pc link i distinct
  have lr (t : State) : ((t.writeReg64 .lr (link)).setPC pc).readReg64 .lr =
      link := by
    simp [State.setPC, State.writeReg64, State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write]
  exact ⟨rfl, rs.1, (kept 0#5 (by decide)).trans rs.2.1, (kept 1#5 (by decide)).trans rs.2.2.1,
    (kept 2#5 (by decide)).trans rs.2.2.2.1, (kept 3#5 (by decide)).trans rs.2.2.2.2.1,
    lr _, rs.2.2.2.2.2.1, rs.2.2.2.2.2.2⟩

theorem fft_entry_registers {base : Word} {s : State} (pc : s.pc = base + 68#64) :
    (fftEntry base s).pc = fftBase base ∧
    (fftEntry base s).sp = s.sp ∧
    (fftEntry base s).readReg64 .x0 = s.readReg64 .x19 ∧
    (fftEntry base s).readReg64 .x1 = inputAddress base arm64ReversalOrderDelta ∧
    (fftEntry base s).readReg64 .x2 = s.readReg64 .x20 ∧
    (fftEntry base s).readReg64 .x3 = inputAddress base arm64InverseDelta ∧
    (fftEntry base s).readReg64 .lr = base + 88#64 ∧
    (fftEntry base s).status = s.status ∧ (fftEntry base s).mem = s.mem := by
  have reducePC : s.pc - 68#64 = base := by rw [pc, BitVec.add_sub_cancel]
  have rs := ready_fft_registers s
  rw [reducePC] at rs
  exact connect s (readyFft s) (fftBase base) (base + 88#64) _ _ rs

set_option maxHeartbeats 2000000 in
theorem fft_wrapper_owned {base : Word} {s : State} (c : Invocation base s)
    (sp : Word) : ∀ e ∈ fftWrapperTrace base sp, CallAccess (scope base s) (observedAccessEvent e) := by
  intro e member
  have code (offset : Nat) (fit : offset + 4 ≤ 144) (p : Word)
      (hit : (observedAccessEvent ⟨base + BitVec.ofNat 64 offset, e.nextPC, sp, sp, []⟩).reads p) :
      (scope base s).protected p := by
    obtain ⟨i, hi, rfl⟩ : ∃ i, i < 4 ∧ p = base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i := by
      rcases hit with hit | ⟨a, hx, _⟩
      · exact hit
      · contradiction
    have listed : codeRegion base ∈ fixedRegions base s := List.mem_cons_self
    refine .inl ⟨_, listed, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.fixedValid _ listed) _ (by change offset + i < 144; omega)
  simp only [fftWrapperTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact ⟨code 68 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 72 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 76 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 80 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 84 (by decide), by simp [observedAccessEvent], fun _ h => h.elim, fun _ h => h.elim⟩

structure FftWrapper {base : Word} {s mid : State} (c : Invocation base s)
    (env : Environment base s) (tick : Nat) (events : List InstructionObservation) (out : State) : Prop where
  run : LinkedSchedule (imageAt base) env tick mid events out
  trace : events = fftWrapperTrace base mid.sp
  cpu : CPUProjection (fftEntry base mid) = CPUProjection out
  cells : SameCellsOn (scope base s).protected mid.mem out.mem
  accesses : ∀ e ∈ events, CallAccess (scope base s) (observedAccessEvent e)

variable {base : Word} {s start mid actual after : State}
    {c : Invocation base s} {env : Environment base s}
    {tick : Nat} {rootEvents wrapperEvents reverseEvents : List InstructionObservation}
    {wrapper : ReversalWrapper (mid := mid) c env (tick + rootEvents.length) wrapperEvents actual}
    {fpcr : BitVec 32}
    (roots : RootsRun (start := start) c env tick rootEvents mid)
    (reverse : ReversalRun wrapper fpcr reverseEvents after)

include roots reverse

theorem ReversalRun.arguments :
    after.pc = base + 68#64 ∧ after.sp = localStack s ∧
    after.readReg64 .x19 = s.readReg64 .x0 ∧ after.readReg64 .x20 = s.readReg64 .x2 := by
  have pc : after.pc = base + 68#64 :=
    reverse.result.returns.trans ((congrArg (·.readReg64 .lr) reverse.admission.cpu).trans
      ((congrArg (·.readReg64 .lr) wrapper.cpu).symm.trans (reversal_entry_registers roots.pc).2.2.2.2.2.1))
  have keep (i : BitVec 5) (h : 18 ≤ i.toNat ∧ i.toNat ≤ 30) :
      after.readReg64 (.gpr i) = (reversalEntry base mid).readReg64 (.gpr i) :=
    (reverse.result.registers.regs i (by exact decide_eq_true h)).trans
      ((congrArg (·.readReg64 (.gpr i)) reverse.admission.cpu).trans
        (congrArg (·.readReg64 (.gpr i)) wrapper.cpu).symm)
  have h19 : (reversalEntry base mid).readReg64 .x19 = mid.readReg64 .x19 := by
    simp [reversalEntry, readyReversal, State.writeReg64, State.readReg64, State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x19]
  have h20 : (reversalEntry base mid).readReg64 .x20 = mid.readReg64 .x20 := by
    simp [reversalEntry, readyReversal, State.writeReg64, State.readReg64, State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x20]
  have entry : (rootsEntry base s).readReg64 .x20 = s.readReg64 .x2 :=
    (Crypto.Kzg.FrFromU64.ARM64.branch_reg (readyRoots s) _ _ 20#5 (by decide)).trans (ready_table s)
  exact ⟨pc,(reverse.finish_ready roots).stack,
    (keep 19#5 (by decide)).trans (h19.trans ((roots.saved ⟨2, by decide⟩).trans (roots_entry_registers base s).2.2.2.2.1)),
    (keep 20#5 (by decide)).trans (h20.trans ((roots.saved ⟨3, by decide⟩).trans entry))⟩

theorem ReversalRun.fixed {r : Region} (listed : r ∈ fixedRegions base s) {p : Word} (hit : r.Contains p) :
    after.mem.cells p = s.mem.cells p :=
  (reverse.kept _ (.inl ⟨_, listed, hit⟩) (fun poly => c.polyFixed _ listed _ ⟨poly, hit⟩)).trans
    (roots.fixed listed hit)

theorem ReversalRun.fft_wrapper :
    ∃ out obs, FftWrapper (mid := after) c env
      (tick + rootEvents.length + wrapperEvents.length + reverseEvents.length) obs out := by
  have pc := (reverse.arguments roots).1
  have loaded : (imageAt base .wrapper).CodeLoaded after.mem := by
    apply codeLoaded_of_cells (c.code .wrapper)
    intro i inside
    have listed : codeRegion base ∈ fixedRegions base s := List.mem_cons_self
    exact reverse.fixed roots listed (caller_region_contains_offset _ (c.fixedValid _ listed) i inside)
  obtain ⟨obs, _, serial, trace⟩ := fft_path pc loaded reverse.result.live
  have seen := trace.trans (fft_trace_exact pc)
  have owned : ∀ e ∈ obs, CallAccess (scope base s) (observedAccessEvent e) :=
    seen.symm ▸ fft_wrapper_owned c after.sp
  change LinkedExecution (imageAt base) after obs (fftEntry base after) at serial
  obtain ⟨out, run, cpu, cells⟩ :=
    serial.scheduled_owned env owned (tick + rootEvents.length + wrapperEvents.length + reverseEvents.length) after rfl (fun _ _ => rfl)
  rw [(fft_entry_registers pc).2.2.2.2.2.2.2.2] at cells
  exact ⟨out, obs, run, seen, cpu, cells, owned⟩

end Crypto.Kzg.Interpolate.ARM64
