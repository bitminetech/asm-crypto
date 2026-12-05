import Proofs.KzgDomain.ARMFinish
import Proofs.HMACSHA256.ARM64FrameTrace

set_option autoImplicit false

namespace Crypto.Kzg.Domain.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (BorrowScope CallAccess Region)
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation SameCellsOn
  observedAccessEvent codeLoaded_of_cells caller_region_contains_offset caller_region_read read8_of_cell runDecoded)
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.Kzg.FrInverse.ARM64 (Restoration restore_effect)

variable {base : Word} {s entry middle reversed callEntry : State} {c : Invocation base s}
variable {env : BorrowEnvironment (scope base s) (fun _ => True)}
variable {firstObs rootObs callObs reverseObs : List InstructionObservation}

theorem SecondCall.fixed {ready : BeforeReversal base s middle} {tick : Nat}
    (done : SecondCall c ready env tick callObs reverseObs callEntry reversed)
    {r : Region} (listed : r ∈ fixedRegions base) {p : Word} (inside : r.Contains p) :
    reversed.mem.cells p = middle.mem.cells p :=
  done.keeps p (c.fixed_held listed inside) (fun hit => c.tableFixed r listed p ⟨hit, inside⟩)

theorem finish_cpu {start : State} (ready : Restoration s start)
    (cells : SameCellsOn (scope base s).protected (borrowedState (scope base s) start).mem start.mem)
    (call : Invocation base s) : Restoration s (borrowedState (scope base s) start) := by
  have entry : start.sp = (savedArea s).base := ready.stack.trans (saved_base s).symm
  have slots (i : Fin 12) (j : Fin 8) : (scope base s).protected (start.sp + BitVec.ofNat 64 (8 * i.val + j.val)) := by
    rw [entry]
    refine .inr (.inl (call.saved_inside _ (caller_region_contains_offset _ call.saved_valid _ ?_)))
    change 8 * i.val + j.val < 96
    have := i.isLt
    have := j.isLt
    omega
  have same (i : Fin 12) (j : Fin 8) : (borrowedState (scope base s) start).mem.cells
      (start.sp + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) =
      start.mem.cells (start.sp + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact cells _ (slots i j)
  refine ⟨ready.stack, ready.aligned, ?_, ?_⟩
  · intro i
    exact (Crypto.ARM64.Imported.canRead_cells_eq _ _ _ 8 (fun j h => same i ⟨j, h⟩)).trans (ready.readable i)
  · intro i
    exact (Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ (same i)).trans (ready.preserved i)

structure FixedCPU (before after : State) : Prop where
  x18 : after.readReg64 .x18 = before.readReg64 .x18
  vectors : after.vregs = before.vregs
  fpsr : after.fpsr = before.fpsr
  tls : after.tpidrEl0 = before.tpidrEl0

theorem FixedCPU.trans {a b c : State} (first : FixedCPU a b) (last : FixedCPU b c) : FixedCPU a c :=
  ⟨last.x18.trans first.x18, last.vectors.trans first.vectors, last.fpsr.trans first.fpsr, last.tls.trans first.tls⟩

theorem FixedCPU.of_projection {a b : State} (same : CPUProjection a = CPUProjection b) : FixedCPU a b :=
  ⟨(congrArg (·.readReg64 .x18) same).symm, (congrArg State.vregs same).symm,
    (congrArg State.fpsr same).symm, (congrArg State.tpidrEl0 same).symm⟩

theorem restored_fixed (s : State) :
    FixedCPU s (Crypto.HMACSHA256.ARM64.restoreState s 96) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp [Crypto.HMACSHA256.ARM64.restoreState, Crypto.HMACSHA256.ARM64.restoreRegs,
    Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.Reg.x18,
    Arm64.RegFile.read, Arm64.RegFile.write]

structure FinishRun (base : Word) (initial before : State) (env : BorrowEnvironment (scope base initial) (fun _ => True))
    (tick : Nat) (obs : List InstructionObservation) (out : State) : Prop where
  ran : LinkedSchedule (imageAt base) env tick before obs out
  access : ∀ e ∈ obs, CallAccess (scope base initial) (observedAccessEvent e)
  trace : obs = Crypto.HMACSHA256.ARM64.frameReturnEvents (base + 0x38#64) (localStack initial) 96
    (initial.readReg64 .lr)
  steps : obs.length = 7
  returns : out.pc = initial.readReg64 .lr
  stack : out.sp = initial.sp
  live : out.status = .Running
  cpu : FixedCPU before out
  cells : SameCellsOn (scope base initial).protected before.mem out.mem
  saved : ∀ i : Fin 12, out.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val) =
    initial.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem run_finish
    (first : FirstCall c env firstObs rootObs entry middle)
    (second : SecondCall c first.before_reversal env (firstObs ++ rootObs).length callObs reverseObs callEntry reversed) :
    ∃ out obs, FinishRun base s reversed env
      (((firstObs ++ rootObs) ++ callObs) ++ reverseObs).length obs out := by
  let viewed := borrowedState (scope base s) reversed
  have cells : SameCellsOn (scope base s).protected viewed.mem reversed.mem := by
    apply borrowed_cells
    intro p held outside
    rcases held with ⟨r, listed, hit⟩ | h
    · have same := (second.fixed listed hit).trans (first.fixed listed hit)
      have perm : reversed.mem.perm p = s.mem.perm p := by simp only [Memory.perm, same]
      change (((reversed.mem.perm p).w && !(reversed.mem.perm p).x) = false)
      rw [perm]
      cases writes : ((s.mem.perm p).w && !(s.mem.perm p).x)
      · rfl
      · exact (outside (c.permissions.write p writes)).elim
    · exact (outside h).elim
  have loaded : (imageAt base .domain).CodeLoaded viewed.mem := by
    apply codeLoaded_of_cells c.domainCode
    intro i inside
    have valid := c.fixedValid (codeRegion base) List.mem_cons_self
    have hit := caller_region_contains_offset _ valid i inside
    exact (cells _ (c.fixed_held List.mem_cons_self hit)).trans
      ((second.fixed List.mem_cons_self hit).trans (first.fixed List.mem_cons_self hit))
  have ready := finish_cpu (restoration first second) cells c
  have pc : viewed.pc = base + 0x38#64 :=
    second.result.returns.trans (reversal_entry_args base middle).2.2.2.2.2.1
  have live : viewed.status = .Running := second.result.live
  obtain ⟨obs, count, replay, observations⟩ := finished_path ready pc live loaded
  have allowed := borrowed_permissions (scope base s) reversed.mem
  obtain ⟨out, ran, cpu, mem⟩ := replay.scheduled env allowed
    (((firstObs ++ rootObs) ++ callObs) ++ reverseObs).length reversed rfl cells
  have effects := restore_effect ready
  have localCPU : FixedCPU reversed (runDecoded finishCode viewed) := by
    have restore := Crypto.HMACSHA256.ARM64.return_code viewed 96 ready.aligned ready.readable
    change FixedCPU reversed (runDecoded (Crypto.HMACSHA256.ARM64.restoreCode 96) viewed)
    rw [restore]
    exact (FixedCPU.of_projection (a := reversed) (b := viewed) rfl).trans (restored_fixed viewed)
  have trace := Crypto.HMACSHA256.ARM64.restore_code_events viewed 96#64 ready.aligned ready.readable
  change Crypto.HMACSHA256.ARM64.decodedEvents finishCode viewed = _ at trace
  have savedLink : viewed.mem.read64 (viewed.sp + 8#64) = s.readReg64 .lr := ready.preserved 1
  rw [savedLink, pc, ready.stack] at trace
  refine ⟨out, obs, ran, replay.borrowed_accesses allowed, observations.trans trace, count,
    (congrArg State.pc cpu).symm.trans effects.1,
    (congrArg State.sp cpu).symm.trans effects.2.1,
    (congrArg State.status cpu).symm.trans (effects.2.2.2.1.trans live),
    localCPU.trans (FixedCPU.of_projection cpu), ?_, fun i => (congrArg (fun u : State => u.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val)) cpu).symm.trans
      (effects.2.2.2.2 i)⟩
  intro p held
  exact (cells p held).symm.trans
    ((congrArg (fun u : Memory => u.cells p) effects.2.2.1).symm.trans (mem p held))

end Crypto.Kzg.Domain.ARM64
