import Proofs.BlsFp6MulVStandard.ARMClipped
import Proofs.BlsFp6MulVStandard.ARMTrace
import Proofs.BlsFp6MulVStandard.ARMPlatform
import Proofs.BlsFp6MulVStandard.ARMFPCR
import Proofs.BlsFp6MulVStandard.EthLibAdapter
import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.BlsFp12Conjugate.Fp6Memory

namespace Crypto.BlsFp6MulVStandard.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.BlsFp6Neg (fullRegion readFp6)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_scoped readFp6_view restore_linked_path)
open Crypto.BlsFp2MulNrStandard.ARM64 (Routes)

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

def Call.Environment {base : Word} (c : Call base) :=
  BorrowEnvironment (scope c.cpu) (fun _ => True)

structure Result {base : Word} (c : Call base) (out : State) : Prop where
  words : readFp6 out.mem (output c.cpu) =
    Crypto.BlsFp6MulV.rotate (readFp6 c.cpu.mem (input c.cpu))
  ethlib : (readFp6 out.mem (output c.cpu)).values =
    ethlibReference (readFp6 c.cpu.mem (input c.cpu)).bytes
  decoded : decodeFp6 (readFp6 out.mem (output c.cpu)).values =
    multiplyByV (readFp6 c.cpu.mem (input c.cpu)).values
  canonical : (readFp6 out.mem (output c.cpu)).canonical
  running : out.status = .Running
  ret : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  status : out.readReg64 .x0 = 0#64
  saved : ∀ i : Fin 12, out.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val) =
    c.cpu.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val)
  platform : Crypto.AES128CTR.ARM64.RegisterFrame keepsPlatform c.cpu out

noncomputable abbrev Call.CallState {base : Word} (c : Call base) := (clipped c).cpu

def traceFor (s : State) {i : Invocation s} (head tail : List InstructionObservation)
    (child : Routes (childInvocation s i)) :=
  head ++ [instructionObservation branch (arguments s)] ++ child.observations ++ tail

private theorem observed_words (m n : Arm64.Memory) (q : Word) (ok : (fullRegion q).Valid)
    (cells : ∀ p, (fullRegion q).Contains p → m.cells p = n.cells p) :
    readFp6 m q = readFp6 n q := by
  rw [Crypto.BlsFp12Conjugate.readFp6_common, Crypto.BlsFp12Conjugate.readFp6_common]
  exact Crypto.BlsFp12Conjugate.readFp6_agree _ _ _ ok cells

private theorem source_words {base : Word} (c : Call base) :
    readFp6 c.CallState.mem (input c.CallState) = readFp6 c.cpu.mem (input c.cpu) := by
  simpa only [Call.CallState, clipped, input, view_mem, view_reg, readFp6_view]

attribute [local irreducible] complete childFinish

private theorem result {base : Word} (c : Call base) (last out : State)
    (wordsAt : readFp6 last.mem (output c.cpu) = Crypto.BlsFp6MulV.rotate (readFp6 c.cpu.mem (input c.cpu)))
    (statusAt : last.status = .Running) (returnAt : last.pc = c.cpu.readReg64 .lr)
    (spAt : last.sp = c.cpu.sp) (zeroAt : last.readReg64 .x0 = 0#64)
    (savedAt : ∀ i : Fin 12, last.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val) =
      c.cpu.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val))
    (platformAt : Crypto.AES128CTR.ARM64.RegisterFrame keepsPlatform c.cpu last)
    (state : CPUProjection last = CPUProjection out)
    (cells : ∀ q, (fullRegion (output c.cpu)).Contains q →
      last.mem.cells q = (view (scope c.cpu) out).mem.cells q) :
    Result c out := by
  have outputWords := observed_words _ _ _ c.inv.boundary.outputValid (fun q held => (cells q held).symm)
  rw [view_mem, readFp6_view] at outputWords
  have words : readFp6 out.mem (output c.cpu) = Crypto.BlsFp6MulV.rotate (readFp6 c.cpu.mem (input c.cpu)) :=
    outputWords.trans wordsAt
  have canonical := c.inv.boundary.canonical
  have agrees : (readFp6 out.mem (output c.cpu)).values =
      ethlibReference (readFp6 c.cpu.mem (input c.cpu)).bytes := by
    rw [words, ethlib_agreement _ canonical]
    exact Crypto.BlsFp6MulV.coefficients_reference _ canonical
  refine ⟨words, agrees, ?_, output_canonical agrees, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [agrees]
    exact decoded_ethlib_agreement _ canonical
  · exact (congrArg State.status state).symm.trans statusAt
  · exact (congrArg State.pc state).symm.trans returnAt
  · exact (congrArg State.sp state).symm.trans spAt
  · exact (congrArg (fun s => s.readReg64 .x0) state).symm.trans zeroAt
  · exact fun i => (congrArg (fun s => s.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val))
        state).symm.trans (savedAt i)
  · exact ⟨fun g held => (congrArg (fun s => s.readReg64 (.gpr g)) state).symm.trans (platformAt.regs g held),
      (congrArg State.vregs state).symm.trans platformAt.vectors,
      (congrArg State.fpsr state).symm.trans platformAt.fpsr,
      (congrArg State.tpidrEl0 state).symm.trans platformAt.threadPointer⟩

theorem ambient_result {base : Word} (c : Call base) (env : c.Environment) :
    ∃ head tail child, Serial c.CallState (clipped c).inv head tail child ∧
      ∃ serial out,
      LinkedExecution (family c.cpu.pc) c.cpu (traceFor c.CallState head tail child) serial ∧
      LinkedSchedule (family c.cpu.pc) env 0 c.cpu (traceFor c.CallState head tail child) out ∧
      Result c out ∧
      (∀ p, ¬ (scope c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p) ∧
      (∀ p, (scope c.cpu).protected p → ¬ (scope c.cpu).exclusive p →
        out.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ e ∈ traceFor c.CallState head tail child, CallAccess (scope c.cpu) (observedAccessEvent e) := by
  have loaded : (wrapper c.CallState.pc).CodeLoaded c.CallState.mem := c.pc.symm ▸ (clipped c).loaded
  obtain ⟨head, tail, child, r⟩ := serial c.CallState (clipped c).inv loaded
  have p := platform c.CallState (clipped c).inv
  have preserved : Crypto.AES128CTR.ARM64.RegisterFrame keepsPlatform c.cpu (complete (childFinish c.CallState)) :=
    ⟨p.regs, p.vectors, p.fpsr, p.threadPointer⟩
  have access := r.full.borrowed_accesses (view_scoped (scope c.cpu) c.cpu.mem)
  obtain ⟨actualFinal, actual, projection, outside⟩ := restore_linked_path r.full c.cpu rfl
  obtain ⟨out, schedule, state, cells⟩ := actual.scheduled_owned env access 0 c.cpu rfl (fun _ _ => rfl)
  refine ⟨head, tail, child, r, actualFinal, out, actual, schedule, result c _ out
    (r.wordResult.trans (congrArg Crypto.BlsFp6MulV.rotate (source_words c))) r.abi.running
    r.abi.returns r.abi.sp r.returnedZero r.abi.saved preserved ?_ ?_, outside, ?_, access⟩
  · rw [projection]
    exact state
  · intro q held
    have own : (scope c.cpu).protected q := .inr (.inr held)
    have eq := congrArg (fun s : State => s.mem.cells q) projection
    change (complete (childFinish c.CallState)).mem.cells q = (view (scope c.cpu) actualFinal).mem.cells q at eq
    refine eq.trans ?_
    rw [view_mem, view_mem]
    simp only [Crypto.BlsFp6Mul.RISCV64.restrictMem]
    rw [cells q own]
  · exact fun p own away => (cells p own).symm.trans (outside p away)

theorem trace_cost {s : State} {i : Invocation s} {head tail child}
    (r : Serial s i head tail child) : (traceFor s head tail child).length = 158 := by
  rw [traceFor, List.length_append, List.length_append, List.length_append, List.length_singleton,
    r.before.event_count, child.count, r.after.event_count]
  decide +kernel

theorem paired_calls {base : Word} (c d : Call base) (same : SamePublic c.cpu d.cpu)
    {headC tailC childC headD tailD childD}
    (r : Serial c.CallState (clipped c).inv headC tailC childC)
    (t : Serial d.CallState (clipped d).inv headD tailD childD) :
    traceFor c.CallState headC tailC childC = traceFor d.CallState headD tailD childD := by
  have h : SamePublic c.CallState d.CallState := ⟨same.pc, same.stack, same.source, same.target, same.link⟩
  exact public_trace h r t

#print axioms ambient_result
#print axioms trace_cost
#print axioms paired_calls

end Crypto.BlsFp6MulVStandard.ARM64
