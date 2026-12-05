import Proofs.BlsFp12MulLine.ARMMultiply
import Proofs.BlsFp12MulLine.ARMAddSubStage
import Proofs.BlsFp12MulLine.ARMNonresidue
import Proofs.BlsFp12MulLine.ARMRotate
import Proofs.BlsFp6Mul.ARMChild

namespace Crypto.BlsFp12MulLine.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.BlsFp6Neg (readFp2 readFp6)
open Crypto.BlsFp6Mul.ARM64 (keepPlatform NonresidueAccess)
open Crypto.AES128CTR.ARM64 (RegisterFrame)

inductive ChildTrace (base : Word) (s t : Arm64.State) :
    Site → List InstructionObservation → Prop where
  | multiply {d a b events} : Replay (Image.multiply2.program base) s BlsFp2Mul.ARM64.code events t →
      ChildTrace base s t (.fp2 d (.multiply a b)) events
  | add2 {d a b events} : Replay (Image.add2.program base) s BlsFp2Add.ARM64.code events t →
      ChildTrace base s t (.fp2 d (.add a b)) events
  | subtract2 {d a b events} : Replay (Image.subtract2.program base) s BlsFp2Sub.ARM64.code events t →
      ChildTrace base s t (.fp2 d (.subtract a b)) events
  | twist {d a} {trace : BlsFp2MulNr.ARM64.Trace} :
      NonresidueAccess s → BlsFp2MulNr.ARM64.Route (base + BitVec.ofInt 64 arm64Twist2Delta) s trace →
      ChildTrace base s t (.fp2 d (.twist a)) (trace.events s)
  | add6 {d a b events} : Replay (Image.add6.program base) s BlsFp6Add.ARM64.code events t →
      ChildTrace base s t (.fp6 d (.add a b)) events
  | subtract6 {d a b events} : Replay (Image.subtract6.program base) s BlsFp6Sub.ARM64.code events t →
      ChildTrace base s t (.fp6 d (.subtract a b)) events
  | rotate {d a} {trace : BlsFp6MulV.ARM64.Trace} :
      BlsFp6MulV.ARM64.Boundary s → BlsFp6MulV.ARM64.Route s.pc s trace →
      ChildTrace base s t (.fp6 d (.rotate a)) (trace.events s)

private theorem child_result {initial s out : Arm64.State} {site : Site}
    (step : Step (layout initial) site s.mem out.mem)
    (ret : out.pc = s.readReg64 .lr) (sp : out.sp = s.sp) (live : out.status = .Running)
    (regs : RegisterFrame keepPlatform s out) : ChildResult initial s out site :=
  ⟨step, ret, sp, live, regs.regs 19#5 (by decide), regs.regs 20#5 (by decide), regs.regs 21#5 (by decide),
    regs.regs 18#5 (by decide), regs.vectors, regs.fpsr, regs.threadPointer⟩

private theorem canonical_lanes {l : Layout} {m : Arm64.Memory} (a : Fp6Slot)
    (ready : ∀ i, (readFp2 m ((a.operand i).address l)).canonical) :
    (readFp6 m (a.address l)).canonical := by
  simp only [Fp6Slot.coefficient_address] at ready
  exact ⟨ready 0, ready 1, ready 2⟩

private theorem lane_in_pair (a b : Fp6Slot) (i : Fin 3) :
    a.operand i ∈ [a.operand 0, a.operand 1, a.operand 2, b.operand 0, b.operand 1, b.operand 2] := by
  fin_cases i
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem lane_in_second (a b : Fp6Slot) (i : Fin 3) :
    b.operand i ∈ [a.operand 0, a.operand 1, a.operand 2, b.operand 0, b.operand 1, b.operand 2] := by
  fin_cases i
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

private theorem lane_in_single (a : Fp6Slot) (i : Fin 3) :
    a.operand i ∈ [a.operand 0, a.operand 1, a.operand 2] := by
  fin_cases i
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
theorem child_execution {base : Word} (c : Invocation base) {s : Arm64.State} (site : Site)
    (placed : Loaded base s) (ctx : Context base c.cpu s) (atCall : Located base c.cpu s site)
    (ready : ∀ a ∈ site.reads, (readFp2 s.mem (a.address (layout c.cpu))).canonical) :
    ∃ out events, LinkedExecution base s events out ∧ ChildResult c.cpu s out site ∧
      ChildTrace base s out site events := by
  cases site with
  | fp2 d op =>
    cases op with
    | multiply a b =>
      obtain ⟨events, path, step, ret, live, frame, trace⟩ := multiply_execution c d a b placed ctx atCall
        (ready _ List.mem_cons_self) (ready _ (List.mem_cons_of_mem _ List.mem_cons_self))
      exact ⟨_, events, path, child_result step ret frame.stack live
        (BlsFp6Mul.ARM64.ModeledCPUABI.register_frame frame), .multiply trace⟩
    | add a b =>
      obtain ⟨events, path, step, ret, live, sp, regs, trace⟩ := addition_execution c d a b placed ctx atCall
        (ready _ List.mem_cons_self) (ready _ (List.mem_cons_of_mem _ List.mem_cons_self))
      exact ⟨_, events, path, child_result step ret sp live regs, .add2 trace⟩
    | subtract a b =>
      obtain ⟨events, path, step, ret, live, sp, regs, trace⟩ := subtraction_execution c d a b placed ctx atCall
        (ready _ List.mem_cons_self) (ready _ (List.mem_cons_of_mem _ List.mem_cons_self))
      exact ⟨_, events, path, child_result step ret sp live regs, .subtract2 trace⟩
    | twist a =>
      have can := ready _ List.mem_cons_self
      obtain ⟨boundary, copy, returning, aligned, write⟩ := nonresidue_access c d a ctx atCall can
      obtain ⟨trace, observed, path, step, ret, live, sp, regs⟩ :=
        nonresidue_execution c d a placed ctx atCall can
      exact ⟨_, _, path, child_result step ret sp live regs,
        .twist ⟨boundary, copy, returning, aligned, write⟩ observed⟩
  | fp6 d op =>
    cases op with
    | add a b =>
      obtain ⟨events, path, result, observed⟩ := Add6.execute c d a b atCall placed ctx
        (canonical_lanes a (fun i => ready _ (lane_in_pair a b i)))
        (canonical_lanes b (fun i => ready _ (lane_in_second a b i)))
      exact ⟨_, events, path, result, .add6 observed⟩
    | subtract a b =>
      obtain ⟨events, path, result, observed⟩ := Sub6.execute c d a b atCall placed ctx
        (canonical_lanes a (fun i => ready _ (lane_in_pair a b i)))
        (canonical_lanes b (fun i => ready _ (lane_in_second a b i)))
      exact ⟨_, events, path, result, .subtract6 observed⟩
    | rotate a =>
      obtain ⟨trace, boundary, observed, path, result⟩ := Rotate.execution c d a atCall placed ctx
        (canonical_lanes a (fun i => ready _ (lane_in_single a i)))
      exact ⟨_, trace.events s, path, result, .rotate boundary observed⟩

end Crypto.BlsFp12MulLine.ARM64
