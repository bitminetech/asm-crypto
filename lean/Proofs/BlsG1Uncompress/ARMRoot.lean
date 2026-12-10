import Proofs.BlsG1Uncompress.ARMRootAdmission
import Proofs.BlsFpSqrt.ARMStandardEqual

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (restore_linked_path view_reg view_mem)
open Crypto.BlsG2Compress.ARM64 (field_words_view)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)

local notation "RootInvocation" => Crypto.BlsFpSqrt.ARM64.Standard.Invocation
local notation "rootScope" => Crypto.BlsFpSqrt.ARM64.Standard.scope
local notation "rootInput" => Crypto.BlsFpSqrt.ARM64.Standard.inputArea
local notation "rootOutput" => Crypto.BlsFpSqrt.ARM64.Standard.outputArea
local notation "rootFrame" => Crypto.BlsFpSqrt.ARM64.Standard.frame

private def rootTarget (n : Nat) : Address :=
  BitVec.ofNat 64 (BlsFpSqrt.status (BlsFpSqrt.reference n))

structure PhysicalRoot (base : Address) (entry out : State) : Prop where
  code : out.readReg64 .x0 = rootTarget (Crypto.BlsFpSqrt.ARM64.Standard.inputValue entry)
  value : ∀ n, BlsFpSqrt.reference (Crypto.BlsFpSqrt.ARM64.Standard.inputValue entry) = some n →
    (readWords out.mem (rootOutput entry).base).value = n
  failure : BlsFpSqrt.reference (Crypto.BlsFpSqrt.ARM64.Standard.inputValue entry) = none →
    ∀ p, (rootOutput entry).Contains p → out.mem.read8 p = entry.mem.read8 p
  returns : out.pc = entry.readReg64 .lr
  live : out.status = .Running
  stack : out.sp = entry.sp
  saved : ∀ r : Fin 31, 18 ≤ r.val →
    out.readReg64 (.gpr (BitVec.ofNat 5 r.val)) = entry.readReg64 (.gpr (BitVec.ofNat 5 r.val))
  frame : ∀ p, ¬(rootScope (sqrtAt base) entry).exclusive p → out.mem.cells p = entry.mem.cells p

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem root_lift {base : Address} (entry : State) (p : RootInvocation (sqrtAt base))
    (cpu : p.cpu = rootView base entry) {viewEnd : State} {events : List InstructionObservation}
    (serial : LinkedExecution (Crypto.BlsFpSqrt.ARM64.Standard.imageAt (sqrtAt base)) p.cpu events viewEnd)
    (result : Crypto.BlsFpSqrt.ARM64.Standard.SerialResult p viewEnd) :
    ∃ out, LinkedExecution (Crypto.BlsFpSqrt.ARM64.Standard.imageAt (sqrtAt base)) entry events out ∧
      PhysicalRoot base entry out := by
  have abi := Crypto.BlsFpSqrt.ARM64.Standard.serial_abi p serial result
  obtain ⟨out, actual, hasView, frame⟩ := restore_linked_path serial entry cpu
  have keep (reg : Arm64.Reg) : p.cpu.readReg64 reg = entry.readReg64 reg := by rw [cpu, rootView, view_reg]
  have finish (reg : Arm64.Reg) : viewEnd.readReg64 reg = out.readReg64 reg := by rw [hasView, view_reg]
  have value : Crypto.BlsFpSqrt.ARM64.Standard.inputValue p.cpu = Crypto.BlsFpSqrt.ARM64.Standard.inputValue entry := by
    unfold Crypto.BlsFpSqrt.ARM64.Standard.inputValue
    rw [cpu]
    change (readWords (rootView base entry).mem (rootInput entry).base).value = _
    rw [rootView, view_mem, field_words_view]
  have stackInView : p.cpu.sp = (rootView base entry).sp := congrArg State.sp cpu
  refine ⟨out, actual, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, frame⟩⟩
  · exact (finish _).symm.trans (result.code.trans (congrArg rootTarget value))
  · intro n accepted
    have known := result.value n (value.symm ▸ accepted)
    rw [hasView, cpu] at known
    change (readWords _ (rootOutput entry).base).value = n at known
    rwa [view_mem, field_words_view] at known
  · intro rejected addr held
    have known := result.failure (value.symm ▸ rejected) addr (by simpa [cpu, rootView, Crypto.BlsFpSqrt.ARM64.Standard.outputArea, view_reg] using held)
    rw [hasView, cpu] at known
    have eq := congrArg (fun cell => cell.map Prod.snd) known
    simp only [rootView, view_mem, Crypto.BlsFp6Mul.RISCV64.restrictMem, Option.map_map] at eq
    cases left : out.mem.cells addr <;> cases right : entry.mem.cells addr <;>
      simp_all [Arm64.Memory.read8]
  · exact (congrArg State.pc hasView).symm.trans (result.pc.trans (keep _))
  · exact (congrArg State.status hasView).symm.trans result.live
  · exact (congrArg State.sp hasView).symm.trans (result.stack.trans stackInView)
  · intro i held
    exact (finish _).symm.trans ((abi.x18_to_x30 i held).trans (keep _))


theorem root_physical {base : Address} (entry : State) (p : RootInvocation (sqrtAt base))
    (cpu : p.cpu = rootView base entry) :
    ∃ out events, LinkedExecution (Crypto.BlsFpSqrt.ARM64.Standard.imageAt (sqrtAt base)) entry events out ∧
      events.length ≤ Crypto.BlsFpSqrt.ARM64.Standard.instructionBound ∧ PhysicalRoot base entry out := by
  have same : Crypto.BlsFpSqrt.ARM64.Standard.SamePublic p p := ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨viewEnd, _, events, bound, serial, _, result, _⟩ := Crypto.BlsFpSqrt.ARM64.Standard.paired same
  obtain ⟨out, actual, facts⟩ := root_lift entry p cpu serial result
  exact ⟨out, events, actual, bound, facts⟩

theorem paired_root_physical {base : Address} (left right : State)
    (p q : RootInvocation (sqrtAt base)) (viewP : p.cpu = rootView base left)
    (viewQ : q.cpu = rootView base right) (same : Crypto.BlsFpSqrt.ARM64.Standard.SamePublic p q) :
    ∃ outP outQ events, events.length ≤ Crypto.BlsFpSqrt.ARM64.Standard.instructionBound ∧
      LinkedExecution (Crypto.BlsFpSqrt.ARM64.Standard.imageAt (sqrtAt base)) left events outP ∧
      LinkedExecution (Crypto.BlsFpSqrt.ARM64.Standard.imageAt (sqrtAt base)) right events outQ ∧
      PhysicalRoot base left outP ∧ PhysicalRoot base right outQ := by
  obtain ⟨_, _, events, bound, pathP, pathQ, resultP, resultQ⟩ := Crypto.BlsFpSqrt.ARM64.Standard.paired same
  obtain ⟨outP, actualP, factsP⟩ := root_lift left p viewP pathP resultP
  obtain ⟨outQ, actualQ, factsQ⟩ := root_lift right q viewQ pathQ resultQ
  exact ⟨outP, outQ, events, bound, actualP, actualQ, factsP, factsQ⟩

structure RootOutcome (base : Address) (origin before out : State) : Prop where
  cursor : Cursor base origin out (CallSite.sqrt.offset + 4)
  status : out.readReg64 .x0 = rootTarget (readWords before.mem (rhsArea origin).base).value
  root : ∀ n, BlsFpSqrt.reference (readWords before.mem (rhsArea origin).base).value = some n →
    (readWords out.mem (yArea origin).base).value = n
  failure : BlsFpSqrt.reference (readWords before.mem (rhsArea origin).base).value = none →
    ∀ p, (yArea origin).Contains p → out.mem.read8 p = before.mem.read8 p
  frame : ∀ p, ¬(sqrtFrame origin).Contains p → ¬(yArea origin).Contains p →
    out.mem.cells p = before.mem.cells p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3500000 in
theorem root_call {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s CallSite.sqrt.start) (ctx : Context base c.cpu s)
    (canonical : (readWords s.mem (rhsArea c.cpu).base).value < modulus) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ RootOutcome base c.cpu s out := by
  let e := entered .sqrt s
  have args := entered_effect .sqrt base s cur.pc
  have geo := sqrt_geometry cur.pc cur.stack
  have exec := invoke_segment .sqrt cur.pc (ctx.loaded .wrapper) cur.live
  have inner := ctx.advance exec (fun a _ => congrArg (fun m : Arm64.Memory => m.cells a) args.memory)
    (fun a _ => congrArg (fun m : Arm64.Memory => m.cells a) args.memory)
  let call := rootInvocationAt c e geo inner (args.live.trans cur.live) args.pc
    (args.stack.trans cur.stack) args.link (by rw [args.memory]; exact canonical)
  obtain ⟨out, _, trace, _, facts⟩ := root_physical e call rfl
  have argument : Crypto.BlsFpSqrt.ARM64.Standard.inputValue e = (readWords s.mem (rhsArea c.cpu).base).value := by
    rw [Crypto.BlsFpSqrt.ARM64.Standard.inputValue, geo.source, args.memory]
  have cursor : Cursor base c.cpu out (CallSite.sqrt.offset + 4) :=
    ⟨facts.returns.trans args.link, facts.stack.trans (args.stack.trans cur.stack),
      (facts.saved 19 (by decide)).trans (args.input.trans cur.inputPointer),
      (facts.saved 20 (by decide)).trans (args.output.trans cur.outputPointer),
      (facts.saved 21 (by decide)).trans (args.header.trans cur.header), facts.live⟩
  refine ⟨out, _, exec.append (embed_sqrt trace), ⟨cursor, facts.code.trans (congrArg rootTarget argument), ?_, ?_, ?_⟩⟩
  · intro n accepted
    have result := facts.value n (argument.symm ▸ accepted)
    rwa [geo.destination] at result
  · intro rejected p held
    have same := facts.failure (argument.symm ▸ rejected) p (by rwa [geo.destination])
    exact same.trans (congrArg (fun m : Arm64.Memory => m.read8 p) args.memory)
  · intro a spillAway outAway
    have outer : ¬(rootScope (sqrtAt base) e).exclusive a := by
      change ¬((rootOutput e).Contains a ∨ (rootFrame e).Contains a)
      rw [geo.stack, geo.destination]
      exact fun h => h.elim outAway spillAway
    exact (facts.frame a outer).trans (congrArg (fun m : Arm64.Memory => m.cells a) args.memory)

end Crypto.BlsG1Uncompress.ARM64
