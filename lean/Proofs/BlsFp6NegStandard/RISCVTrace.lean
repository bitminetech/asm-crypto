import Proofs.BlsFp6NegStandard.RISCVRun
import Proofs.BlsFp2NegStandard.RISCVPath

namespace Crypto.BlsFp6NegStandard.RISCV64

open Crypto.BlsFp6Neg

open Crypto.RISCV64 (CPU Reg)
open Crypto.AES128CTR.RISCV64 (observations observations_append runDecoded)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public)
open Crypto.Poly1305.RISCV64 (callerLeave)

abbrev SamePublic := Crypto.BlsFp2NegStandard.RISCV64.SamePublic

private theorem child_public {s t u v : CPU} {lane : Fin 3}
    (same : SamePublic s t) (leftReady : Ready s u lane) (rightReady : Ready t v lane) :
    SamePublic (dispatch lane u) (dispatch lane v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [dispatch_target s lane u leftReady.pc, dispatch_target t lane v rightReady.pc]
    simp [calleeAddr, same.pc]
  · rw [dispatch_reg lane u 2#5 (by decide), dispatch_reg lane v 2#5 (by decide),
      leftReady.stack, rightReady.stack, same.sp]
  · rw [dispatch_link, dispatch_link, leftReady.pc, rightReady.pc, same.pc]
  · rw [dispatch_reg lane u 11#5 (by decide), dispatch_reg lane v 11#5 (by decide),
      leftReady.output, rightReady.output, same.output]
  · rw [dispatch_reg lane u 10#5 (by decide), dispatch_reg lane v 10#5 (by decide),
      leftReady.left, rightReady.left, same.left]


private structure PreparedStages (s : CPU) : Prop where
  lowMem : MemoryProgress s (firstReady s) 0
  middle : Ready s (secondReady s) 1
  midMem : MemoryProgress s (secondReady s) 1
  high : Ready s (thirdReady s) 2
  highMem : MemoryProgress s (thirdReady s) 2
  first : Returned s (firstReturned s) 0
  second : Returned s (secondReturned s) 1
  third : Returned s (thirdReturned s) 2

private theorem prepared (s : CPU) (b : Boundary s) : PreparedStages s := by
  have initial : MemoryProgress s (firstReady s) 0 :=
    ⟨fun p _ _ => congrArg (fun m : Crypto.RISCV64.Memory => m.cells p)
      (Crypto.BlsFp2NegStandard.RISCV64.lower_setup s).mem, fun i impossible => by omega⟩
  obtain ⟨one, firstMemory⟩ := advance s (firstReady s) b 0 (first_ready s) initial
  have middle := next_ready s (firstReturned s) 0 1 one (by decide) (by decide)
  have midProg := memory_progress_congr (prepare_nonzero 1 (by decide) (firstReturned s)).1.symm firstMemory
  obtain ⟨two, secondMemory⟩ := advance s (secondReady s) b 1 middle midProg
  have upper := next_ready s (secondReturned s) 1 2 two (by decide) (by decide)
  have upperProg := memory_progress_congr (prepare_nonzero 2 (by decide) (secondReturned s)).1.symm secondMemory
  exact ⟨initial, middle, midProg, upper, upperProg, one, two,
    (advance s (thirdReady s) b 2 upper upperProg).1⟩

private theorem empty_regs (s t : CPU) : ∀ r ∈ ([] : List Reg) ++ [], s.reg r = t.reg r := by simp

private theorem stack_regs (s t : CPU) (sp : s.reg 2#5 = t.reg 2#5) :
    ∀ r ∈ ([2] : List Reg), s.reg r = t.reg r := by
  intro r member
  have only : r = 2#5 := by simpa using member
  subst r
  exact sp

private theorem entry_public {s t : CPU} (same : SamePublic s t) : observations enter s = observations enter t := by
  have stackBase : (savedArea s).base = (savedArea t).base := by
    simp only [savedArea, Crypto.Poly1305.RISCV64.savedBase, same.sp]
  have allocatePC : (runDecoded allocate s).pc = (runDecoded allocate t).pc := by
    rw [(Crypto.BlsFp2NegStandard.RISCV64.after_allocate s).1, (Crypto.BlsFp2NegStandard.RISCV64.after_allocate t).1, same.pc]
  have allocateSP : (runDecoded allocate s).reg 2#5 = (runDecoded allocate t).reg 2#5 :=
    (Crypto.BlsFp2NegStandard.RISCV64.after_allocate s).2.trans
      (stackBase.trans (Crypto.BlsFp2NegStandard.RISCV64.after_allocate t).2.symm)
  have start := sized_phase_public wrapper_accesses.1 (by decide +kernel) same.pc (empty_regs s t)
  have saved := sized_phase_public wrapper_accesses.2.1 (by decide +kernel) allocatePC
    (stack_regs _ _ allocateSP)
  rw [show enter = allocate ++ saves from Crypto.BlsFp2NegStandard.RISCV64.enter_parts]
  simp only [observations_append]
  exact congrArg₂ List.append start saved

private theorem exit_public {s t u v : CPU} (same : SamePublic s t)
    (leftReturn : Returned s u 2) (rightReturn : Returned t v 2) :
    observations ((callerLeave 0).map Crypto.AES128CTR.RISCV64.Op.core) u =
      observations ((callerLeave 0).map Crypto.AES128CTR.RISCV64.Op.core) v := by
  have atExit : u.pc = v.pc := by rw [leftReturn.pc, rightReturn.pc, same.pc]
  have sp : u.reg 2#5 = v.reg 2#5 := by rw [leftReturn.stack, rightReturn.stack, same.sp]
  have loads := sized_phase_public wrapper_accesses.2.2.2.2.2.1 (by decide +kernel) atExit
    (stack_regs _ _ sp)
  have retPC : (runDecoded reload u).pc = (runDecoded reload v).pc := by
    rw [Crypto.AES128CTR.RISCV64.linear_run_pc reload u (by decide +kernel),
      Crypto.AES128CTR.RISCV64.linear_run_pc reload v (by decide +kernel), atExit]
  have ret := sized_phase_public wrapper_accesses.2.2.2.2.2.2 (by decide +kernel) retPC (empty_regs _ _)
  rw [Crypto.BlsFp2NegStandard.RISCV64.leave_parts]
  simp only [observations_append]
  exact congrArg₂ List.append loads ret

private theorem child_observations {s t u v : CPU} (a : Boundary s) (b : Boundary t)
    (same : SamePublic s t) (lane : Fin 3) (leftReady : Ready s u lane) (rightReady : Ready t v lane)
    (leftMem : MemoryProgress s u lane.val) (rightMem : MemoryProgress t v lane.val) :
    Crypto.BlsFp2NegStandard.RISCV64.observation (dispatch lane u) =
      Crypto.BlsFp2NegStandard.RISCV64.observation (dispatch lane v) := by
  exact Crypto.BlsFp2NegStandard.RISCV64.public_trace
    (entry_facts s u a lane leftReady leftMem).boundary
    (entry_facts t v b lane rightReady rightMem).boundary
    (child_public same leftReady rightReady)

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 12000 in
theorem public_trace {s t : CPU} (a : Boundary s) (b : Boundary t) (same : SamePublic s t) :
    observation s = observation t := by
  have x := prepared s a
  have y := prepared t b
  have readyLow := first_ready s
  have readyLow' := first_ready t
  have site1 : (firstReady s).pc = (firstReady t).pc := by rw [readyLow.pc, readyLow'.pc, same.pc]
  have site2 : (secondReady s).pc = (secondReady t).pc := by rw [x.middle.pc, y.middle.pc, same.pc]
  have site3 : (thirdReady s).pc = (thirdReady t).pc := by rw [x.high.pc, y.high.pc, same.pc]
  have call1 := sized_phase_public (wrapper_accesses.2.2.1 0) (by decide +kernel) site1 (empty_regs _ _)
  have call2 := sized_phase_public (wrapper_accesses.2.2.1 1) (by decide +kernel) site2 (empty_regs _ _)
  have call3 := sized_phase_public (wrapper_accesses.2.2.1 2) (by decide +kernel) site3 (empty_regs _ _)
  have ret1 : (firstReturned s).pc = (firstReturned t).pc := by rw [x.first.pc, y.first.pc, same.pc]
  have ret2 : (secondReturned s).pc = (secondReturned t).pc := by rw [x.second.pc, y.second.pc, same.pc]
  have args2 := sized_phase_public wrapper_accesses.2.2.2.1 (by decide +kernel) ret1 (empty_regs _ _)
  have args3 := sized_phase_public wrapper_accesses.2.2.2.2.1 (by decide +kernel) ret2 (empty_regs _ _)
  have quad1 := child_observations a b same 0 readyLow readyLow' x.lowMem y.lowMem
  have quad2 := child_observations a b same 1 x.middle y.middle x.midMem y.midMem
  have quad3 := child_observations a b same 2 x.high y.high x.highMem y.highMem
  have entry := entry_public same
  have ending := exit_public same x.third y.third
  simp only [observation, firstEntry, secondEntry, thirdEntry,
    entry, call1, quad1, args2, call2, quad2, args3, call3, quad3, ending]

end Crypto.BlsFp6NegStandard.RISCV64
