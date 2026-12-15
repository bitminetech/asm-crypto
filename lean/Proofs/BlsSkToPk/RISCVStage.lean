import Proofs.BlsSkToPk.RISCVReturn

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (view restricted_scope)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
variable {base : Addr} {s t u : CPU}
open Crypto.BlsG1Compress.RISCV64 (Caller scope point clip SerialPath AmbientResult)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
local notation "BCFrame" => Crypto.BlsG1Compress.RISCV64.frame
local notation "BCOut" => Crypto.BlsG1Compress.RISCV64.output
local notation "BCEvents" => Crypto.BlsG1Compress.RISCV64.Events

open Crypto.BlsG1Mul.Standard.RISCV64 (traceCount)
variable {c : Call base} {env : c.Environment} {e : Events} {m : Machine}

theorem rejected (env : c.Environment) (p : ParseRun c.entry e)
    (bad : accepted (key c.entry) = false) :
    ∃ m t, Front env (e ++ [[.fetch (c.entry.pc+40#64) 2]]) m t := by
  have r : Resources c.entry := c.resources
  obtain ⟨path,h⟩ := gate_path p r.start.parser.code r.start.rights
  obtain ⟨m,t,seg,v⟩ := advance r (initial env) env.schedule 0 (entry_view c) path
  have mem := h.memory.failure bad
  have ownedCells (p) (hit : (scopeAt c.entry).exclusive p) :
      t.mem.cells p = (launched c.entry).mem.cells p := by rw [← v.owned p hit,mem]
  refine ⟨m,t,Or.inl seg.path,seg.running,seg.system,?_,seg.rights,
    ⟨?_,(v.reg _).symm.trans h.stack,fun p hit => ownedCells p (.inl (r.savedInside p hit)),
      fun _ => (v.reg _).symm.trans h.result⟩,?_,?_,seg.frame,seg.gp,seg.tp⟩
  · rw [List.length_append,headBound]
    have len := parse_length p
    exact Nat.le_trans (show e.length+1 ≤ 268 by omega) (Nat.le_add_left _ _)
  · rw [← v.pc,h.pc,destination,suffixPC,bad];rfl
  · intro bytes eq
    rw [rejected_result bad] at eq
    contradiction
  · intro _ p hit
    have first : Launched c.entry.pc c.entry (launched c.entry) := launch_effect _ _ rfl
    refine (ownedCells p (.inr hit)).trans ((first.outside r.good p
      (fun x => r.outputAway _ hit (.inr x))).trans ?_)
    have same := congrArg (fun s : CPU => s.mem.cells p) (entry_view c)
    exact same.trans (owned (scopeAt c.entry) c.cpu.mem p (.inr hit))

structure Staged (env : c.Environment) (e : Events) (m : Machine)
    (child : Caller (compressBase c.entry.pc)) : Prop where
  path : Segment c.entry env.schedule 0 env.machine c.cpu e m child.cpu
  ready : Ready c.entry child.cpu
  bound : e.length ≤ traceCount + 268

theorem stage (env : c.Environment) (ok : accepted (key c.entry) = true)
    (path : Replay (imagesAt c.entry) c.entry e t) (h : AtCompress c.entry t)
    (bound : e.length ≤ traceCount + 268) :
    ∃ m child, Staged env e m child := by
  have r : Resources c.entry := c.resources
  obtain ⟨m,u,seg,v⟩ := advance r (initial env) env.schedule 0 (entry_view c) path
  obtain ⟨child,rfl,data⟩ := ready r h ok path v
  exact ⟨m,child,seg,data,bound⟩

theorem accept {child : Caller (compressBase c.entry.pc)}
    (a : Staged env e m child) {f : BCEvents} {x y z : CPU} (run : SerialPath (clip child) f x y z) :
    ∃ n t, Front env (e ++ f.all) n t := by
  obtain ⟨n,out,z⟩ := compression_step c.resources child a.ready env.schedule e.length
    env.event env.permitted a.path.running run
  refine ⟨n,out,.inr ⟨m,child.cpu,e,f.all,a.path.path,z.path,rfl⟩,
    z.running,a.path.system.trans z.system,?_,a.path.rights.append z.rights,z.site,z.value,?_,
    a.path.frame.trans z.frame,z.gp.trans a.path.gp,z.tp.trans a.path.tp⟩
  · rw [List.length_append,headBound,Nat.add_right_comm]
    exact Nat.add_le_add a.bound run.bound
  · rw [accepted_status,a.ready.ok];simp

theorem child_pair {x y : Addr} (pc : x = y) (a : Caller x) (b : Caller y)
    (same : BlsG1Compress.RISCV64.SamePublic a.cpu b.cpu) :
    ∃ (e f : BCEvents) (i j k u v w : CPU), e.all = f.all ∧
       SerialPath (clip a) e i j k ∧ SerialPath (clip b) f u v w := by
  subst y
  exact BlsG1Compress.RISCV64.complete_pair (clip a) (clip b)
    ⟨same.stack,same.input,same.output,same.returnAddress⟩

end Crypto.BlsSkToPk.RISCV64
