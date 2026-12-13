import Models.HKDFExpandProfiles
import Proofs.HKDFSHA256.RISCV64ExpandEqual
import Proofs.HKDFSHA256.RISCV64ExpandGrants
import Proofs.HKDFSHA256.ExpandReference

namespace Crypto.HKDFSHA256.RISCV64.hkdf_expand

open Crypto.Baseline Crypto.RISCV64 Crypto.RISCV64.SailPort Crypto.Reference
open Crypto.HMACSHA256.RISCV64
  (LinkedSailRun ProgramExecution routineAddress LinkedSailText key finish shaAddress)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp6Mul.RISCV64 (view)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

structure Invocation (base : Addr) where
  call : ExpandInvocation base
  machine : Machine
  board : ScalarBoard machine
  original : StateAgrees machine call.state
  text : LinkedSailText base call.state
  placement : Crypto.HMACSHA256.RISCV64.LinkedSailPlacement base
  expandRAM : RAMWindow (routineAddress base expand) expand.image.size
  keyRAM : RAMWindow (routineAddress base key) key.image.size
  finishRAM : RAMWindow (routineAddress base finish) finish.image.size
  suffix : ∀ j : Fin 2, call.state.mem.read8
    (routineAddress base expand + BitVec.ofNat 64 (expand.image.size + j.val)) =
      ExpandProfile.riscvReturnFetchSuffix[j.val]!.toBitVec
  ram : ∀ p, call.scope.protected p → 0x80000000 ≤ p.toNat ∧ p.toNat < 0x100000000

structure Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule c.call.scope.protected
  effect : Nat → CPU → AccessEvent
  allowed : ∀ tick state, EnvironmentAccess c.call.scope (effect tick state)
  stable : Crypto.HMACSHA256.RISCV64.KeepsLinkedText base schedule

def Invocation.Execution {base : Addr} (c : Invocation base) (env : Environment c)
    (tick : Nat) (out : CPU) (machine : Machine) (trace : List (List Access)) : Prop :=
  LinkedSailRun base env.schedule tick c.machine c.call.state trace machine out ∧
    (∀ event ∈ trace, ∀ a ∈ event, CallAccess c.call.scope (memoryEvent a)) ∧
    trace.getLast? = some [.fetch (routineAddress base expand + 0x1e8#64) 2]

def Invocation.Result {base : Addr} (c : Invocation base) (out : CPU) (machine : Machine) : Prop :=
  ExpandResult c.call.buffers c.call.state out c.call.prk c.call.info c.call.length c.call.scope.protected ∧
    StateAgrees machine out ∧ SystemRegistersAgree c.machine machine

private noncomputable def Invocation.clipped {base : Addr} (c : Invocation base) : ExpandInvocation base :=
  { c.call with
    state := view c.call.scope c.call.state
    caller := c.call.caller.clipped c.expandRAM c.keyRAM c.finishRAM }

private theorem realize {base : Addr} (c : Invocation base) (env : Environment c) (tick : Nat)
    {serial : CPU} {trace : List (List Access)}
    (run : ProgramExecution base c.clipped.state trace serial)
    (res : ExpandResult c.call.buffers c.clipped.state serial c.call.prk c.call.info c.call.length (fun _ => True))
    (last : trace.getLast? = some [.fetch (routineAddress base expand + 0x1e8#64) 2]) :
    ∃ out machine, c.Execution env tick out machine trace ∧ c.Result out machine := by
  obtain ⟨actualSerial, actualSteps, original, frame, grants⟩ :=
    restoreExpandExecution run c.call.state rfl
  subst serial
  have shaInScope (i : Nat) (hi : i < codeEnd) :
      c.call.scope.protected (shaAddress base + BitVec.ofNat 64 i) := by
    have codeFits : codeEnd ≤ image.size := by decide +kernel
    exact .inl (.inl (.inr (.inr (.inr
      (caller_region_contains_offset _ c.call.caller.shaCode.valid i (hi.trans_le codeFits))))))
  obtain ⟨out, observed, result, owned⟩ :=
    c.call.scheduled_result_from_scope env.schedule tick actualSteps (res.restore frame) grants shaInScope
  have path := observed.placed_from_text c.board c.text c.placement env.stable c.call.scope c.ram owned
    (certified_hkdf_decode c.board) sha_certificate_at_accepted
  obtain ⟨machine, actual, view, system⟩ := path.observed c.board (fun _ _ => rfl) c.original
  exact ⟨out, machine, ⟨actual, owned, last⟩, result, view, system⟩

theorem scheduled {base : Addr} (c : Invocation base) (env : Environment c) (tick : Nat) :
    ∃ out machine trace, c.Execution env tick out machine trace ∧ c.Result out machine ∧
      trace.length ≤ expandStepBound c.call.prk.bytes.size c.call.info.bytes.size := by
  obtain ⟨serial, trace, run, budget, result, last⟩ := c.clipped.caller.execution_with_return
  obtain ⟨out, machine, actual, value⟩ := realize c env tick run result last
  exact ⟨out, machine, trace, actual, value, budget⟩

theorem scheduled_pair {base : Addr} (c d : Invocation base) (same : c.call.Public d.call)
    (envC : Environment c) (envD : Environment d) (tickC tickD : Nat) :
    ∃ outC outD mC mD trace, c.Execution envC tickC outC mC trace ∧ d.Execution envD tickD outD mD trace ∧
      c.Result outC mC ∧ d.Result outD mD ∧ outC.pc = outD.pc ∧
      trace.length ≤ expandStepBound c.call.prk.bytes.size c.call.info.bytes.size := by
  have sameClipped : c.clipped.Public d.clipped := same
  obtain ⟨_, _, trace, runC, runD, resC, resD, last, bound⟩ :=
    ExpandInvocation.executions_agree_with_return sameClipped
  obtain ⟨outC, mC, actualC, valueC⟩ := realize c envC tickC runC resC last
  obtain ⟨outD, mD, actualD, valueD⟩ := realize d envD tickD runD resD last
  exact ⟨outC, outD, mC, mD, trace, actualC, actualD, valueC, valueD,
    valueC.1.pc.trans (same.2.2.trans valueD.1.pc.symm), bound⟩

def SailReference : Prop :=
  ∀ {base} (c : Invocation base) (env : Environment c),
    ∃ out machine trace, c.Execution env 0 out machine trace ∧ c.Result out machine ∧
      trace.length ≤ expandStepBound c.call.prk.bytes.size c.call.info.bytes.size

def SailConcurrency : Prop :=
  ∀ {base} (c : Invocation base) (env : Environment c) (tick : Nat),
    ∃ out machine trace, c.Execution env tick out machine trace ∧ c.Result out machine ∧
      trace.length ≤ expandStepBound c.call.prk.bytes.size c.call.info.bytes.size

def SailPublicPair : Prop :=
  ∀ {base} (c d : Invocation base) (_ : c.call.Public d.call)
    (envC : Environment c) (envD : Environment d) (tickC tickD : Nat),
    ∃ outC outD mC mD trace, c.Execution envC tickC outC mC trace ∧ d.Execution envD tickD outD mD trace ∧
      c.Result outC mC ∧ d.Result outD mD ∧ outC.pc = outD.pc ∧
      trace.length ≤ expandStepBound c.call.prk.bytes.size c.call.info.bytes.size

def SailDisclosure : Prop :=
  ∀ {base} (c : Invocation base) (env : Environment c) (tick : Nat)
    {out machine trace} (_ : c.Execution env tick out machine trace),
    ∀ event ∈ trace, ∀ a ∈ event, CallAccess c.call.scope (memoryEvent a)

def SailEffects : Prop :=
  ∀ {base} (c : Invocation base) (env : Environment c) (tick : Nat)
    {out machine trace} (_ : c.Execution env tick out machine trace),
    ∀ event ∈ trace, ∀ a ∈ event,
      (∀ s i, ¬DataRace (memoryEvent a) (env.effect i s)) ∧
      (∀ p, ¬(memoryEvent a).releases p ∧ ¬(memoryEvent a).changesProtection p)

def scheduledRequirements : Stateless.Requirements where
  referenceAndSafety := SailReference
  concurrentExecution := SailConcurrency
  publicControlAndAddresses := SailPublicPair
  permittedDisclosures := SailDisclosure
  instructionTiming := SailPublicPair
  leafAndEffects := SailEffects

theorem scheduled_equal : Stateless.Equal scheduledRequirements where
  referenceAndSafety c env := scheduled c env 0
  concurrentExecution := scheduled
  publicControlAndAddresses := scheduled_pair
  permittedDisclosures := by
    intro base c env tick out machine trace run
    exact run.2.1
  instructionTiming := scheduled_pair
  leafAndEffects := by
    intro base c env tick out machine trace run event member a present
    have owned := run.2.1 event member a present
    exact ⟨fun s i => borrow_accesses_race_free _ _ _ owned (env.allowed i s),
      fun p => ⟨owned.2.2.1 p, owned.2.2.2 p⟩⟩

end Crypto.HKDFSHA256.RISCV64.hkdf_expand
