import Proofs.BlsSimpleSwu.ARMDenominator
import Proofs.BlsSimpleSwu.ARMZeroTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded caller_region_read)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (run_append)

variable {base : Address} {s t : State}

def special (origin : State) := zeroTest (denominator (scaled (parameter origin)))
def route (zero : Bool) : Nat := if zero then 188 else 236

def decisionEvents (base sp : Address) (zero : Bool) :=
  scanEvents (base + 100) sp (sp + 288) ++
    [⟨base + 184, base + BitVec.ofNat 64 (route zero), sp, sp, []⟩]

private def branch : Instr := .bCond .NE 52

theorem decision_shape : zeroBlock = zeroCode ++ [branch] := by decide +kernel

private theorem branch_effect (u : State) :
    execute branch u = u.setPC (u.pc + (if u.pstate.z then 4#64 else 52#64)) := by
  cases cond : u.pstate.z <;>
    simp [execute, branch, Arm64.execInstWithSvc, Arm64.ConditionHolds, cond, State.setPC, State.advancePC]

theorem scan_reads (c : Invocation base) (h : Denominator base c.cpu s) : ZeroReads s := by
  intro i
  have r := caller_region_read s.mem ((Operand.work 3).region (layout base c.cpu))
    (Operand.valid (layout_valid c) (.work 3)) (operand_read c h.context (.work 3)) (8 * i.val) 8
    (by change 8 * i.val + 8 ≤ 96; omega)
  rw [h.cursor.stack]
  exact r

structure Decision (base : Address) (origin current : State) : Prop extends
    LocalState base origin current (route (special origin)) where
  scale : read (layout base origin) current.mem (.work 1) = scaled (parameter origin)
  value : read (layout base origin) current.mem (.work 3) = denominator (scaled (parameter origin))

private theorem branch_reg (u : State) (r : Arm64.Reg) :
    (execute branch u).readReg64 r = u.readReg64 r := by
  rw [branch_effect]
  rfl

theorem decide_path (c : Invocation base) (h : Denominator base c.cpu s) :
    ∃ out, LinkedExecution (imageAt base) s (decisionEvents base (workingStack c.cpu) (special c.cpu)) out ∧
      Decision base c.cpu out := by
  have access := scan_reads c h
  let u := runDecoded zeroCode s
  let out := execute branch u
  have scan : Zeroed s u := zero_effect s access
  have branchStep : out = u.setPC (u.pc + (if u.pstate.z then 4#64 else 52#64)) := branch_effect u
  have flag : u.pstate.z = special c.cpu := by
    rw [scan.zero, h.cursor.stack, special, ← h.value]
    rfl
  have here : u.pc = base + 184#64 := by
    rw [scan.pc, h.cursor.pc, BitVec.add_assoc]
    rfl
  have pc : out.pc = base + BitVec.ofNat 64 (route (special c.cpu)) := by
    rw [branchStep, State.setPC, flag, here, BitVec.add_assoc]
    cases special c.cpu <;> rfl
  have live : out.status = .Running := by rw [branchStep]; exact scan.status.trans h.cursor.live
  have same : out.mem = s.mem := by rw [branchStep]; exact scan.memory
  have stack : out.sp = workingStack c.cpu := by rw [branchStep]; exact scan.stack.trans h.cursor.stack
  have run : runDecoded zeroBlock s = out := by rw [decision_shape, run_append]; rfl
  have trace : decodedEvents zeroBlock s = decisionEvents base (workingStack c.cpu) (special c.cpu) := by
    rw [decision_shape, decodedEvents_append, zero_trace s access]
    change scanEvents s.pc s.sp (s.sp + 288) ++ ([⟨u.pc, out.pc, u.sp, out.sp, []⟩] : List InstructionObservation) = _
    rw [here, pc, stack, scan.stack, h.cursor.stack, h.cursor.pc]
    rfl
  obtain ⟨events, replay, path⟩ := wrapper_segment zero_checked h.cursor.pc (h.context.loaded .wrapper)
    (run.symm ▸ live)
  rw [Crypto.BlsG2Neg.ARM64.replay_observes replay, trace, run] at path
  have keep (p : Address) : out.mem.cells p = s.mem.cells p := congrArg (fun m : Arm64.Memory => m.cells p) same
  refine ⟨out,path,⟨⟨⟨pc,stack,?_,?_,?_,live⟩,
    h.context.advance path (fun p _ => keep p) (fun p _ => keep p), ?_, ?_⟩, ?_, ?_⟩⟩
  · exact (branch_reg u .x19).trans (scan.output.trans h.cursor.outputPointer)
  · exact (branch_reg u .x20).trans (scan.input.trans h.cursor.inputPointer)
  · exact (branch_reg u .x21).trans (scan.table.trans h.cursor.table)
  · exact fun p held => (keep p).trans (h.saved p held)
  · exact fun p away => (keep p).trans (h.frame p away)
  · rw [same]; exact h.scale
  · rw [same]; exact h.value

theorem paired_decision (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    ∃ sa sb ev, ev.length = denominatorSteps + 22 ∧
      LinkedExecution (imageAt base) a.cpu ev sa ∧ LinkedExecution (imageAt base) b.cpu ev sb ∧
      Decision base a.cpu sa ∧ Decision base b.cpu sb := by
  obtain ⟨_,_,_,n,pa,pb,ha,hb⟩ := paired_denominator a b same
  obtain ⟨sa,ea,fa⟩ := decide_path a ha
  obtain ⟨sb,eb,fb⟩ := decide_path b hb
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 976#64) same.stack
  have eq : special a.cpu = special b.cpu := by rw [special, special, same.field]
  rw [← work, ← eq] at eb
  refine ⟨sa,sb,_,?_,pa.append ea,pb.append eb,fa,fb⟩
  rw [List.length_append,n]
  rfl

#print axioms decision_shape
#print axioms scan_reads
#print axioms decide_path
#print axioms paired_decision

end Crypto.BlsSimpleSwu.ARM64
