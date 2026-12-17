import Proofs.KzgComputeCellsAndKzgProofs.ARMHistory
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
open EthLib.Cryptography.Kzg (TrustedSetup)
variable {st otherSetup : TrustedSetup}

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Arm64 (State)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.ARM64.Imported (ModeledCPUABI nonvolatile InstructionObservation)
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

variable {base : Word} {s u v out : State} {size k off : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {fpcr : BitVec 32} {es f : Trace}

def answer (u : State) (s : State) (size : Nat) :=
  (u.readReg64 .x0,if u.readReg64 .x0 = 0 then some (ExtendedCells.readCells (buffers s size).output u.mem, Fk20.readProofs (buffers s size).fk.out u.mem) else none)

structure Value (st : TrustedSetup) (c : Invocation rom base s size) (u : State) : Prop where
  exactResult : reference size st (blob s) = answer u s size
  failure : u.readReg64 .x0 ≠ 0 → OutputSame c u

theorem Value.after (v₀ : Value st c u) (same : Preserved c u v) (status : v.readReg64 .x0 = u.readReg64 .x0) :
    Value st c v := by
  constructor
  · by_cases fit : required ≤ size
    · rw [v₀.exactResult,answer,answer,status,same.cells,same.proofs fit]
    · have bad : u.readReg64 .x0 ≠ 0 := by
        have fst := congrArg Prod.fst v₀.exactResult
        rw [small st (blob s) (Nat.lt_of_not_ge fit)] at fst
        exact fun eq => (by decide : (1 : BitVec 64) ≠ 0) (fst.trans eq)
      rw [v₀.exactResult,answer,answer,status,if_neg bad,if_neg bad]
  · intro bad
    exact same.same (v₀.failure (status ▸ bad))

theorem Value.space (v₀ : Value st c u) (fit : required ≤ size) : u.readReg64 .x0 ≠ 1 := by
  have fst : (reference size st (blob s)).1 = u.readReg64 .x0 := congrArg Prod.fst v₀.exactResult
  rw [← fst,reference,if_neg (Nat.not_lt.mpr fit)]
  split <;> dsimp only <;> decide

structure Result (st : TrustedSetup) (c : Invocation rom base s size) (out : State) : Prop extends Value st c out where
  sufficient : required ≤ size → out.readReg64 .x0 ≠ 1
  returns : out.pc = s.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI s out
  frame : ∀ p, (scope rom base s size).protected p → ¬(scope rom base s size).exclusive p → out.mem.cells p = s.mem.cells p

private theorem finish_nonvolatile {base : Word} {s start out : State} {c : Invocation rom base s size}
    {env : Environment rom base s size} {tick : Nat} {obs : List InstructionObservation}
    (finished : FinishRun off (state := start) c env tick obs out) (fixed : FixedCPU s out) :
    nonvolatile out = nonvolatile s := by
  funext i
  obtain ⟨i, bound⟩ := i
  interval_cases i
  · exact fixed.x18
  · exact finished.saved ⟨2, by decide⟩
  · exact finished.saved ⟨3, by decide⟩
  · exact finished.saved ⟨4, by decide⟩
  · exact finished.saved ⟨5, by decide⟩
  · exact finished.saved ⟨6, by decide⟩
  · exact finished.saved ⟨7, by decide⟩
  · exact finished.saved ⟨8, by decide⟩
  · exact finished.saved ⟨9, by decide⟩
  · exact finished.saved ⟨10, by decide⟩
  · exact finished.saved ⟨11, by decide⟩
  · exact finished.saved ⟨0, by decide⟩
  · exact finished.saved ⟨1, by decide⟩




structure Restoring (st : TrustedSetup) (c : Invocation rom base s size) (u : State) (off : Nat) : Prop where
  intact : Intact c u
  resume : Resume s s u
  pc : u.pc = base + BitVec.ofNat 64 off
  site : off = 132 ∨ off = 164
  value : Value st c u

def Execution (c : Invocation rom base s size) (env : Environment rom base s size) (fpcr : BitVec 32) (events : Trace) (out : State) :=
  ∃ es f u, events = es ++ f ∧ History c env fpcr es u ∧
    FramedPhase env fpcr es.length u f out

structure Done (st : TrustedSetup) (c : Invocation rom base s size) (env : Environment rom base s size) (fpcr : BitVec 32) (k : Nat)
    (events : Trace) (out : State) : Prop where
  path : Execution c env fpcr events out
  allowed : Allowed rom base s size events
  bound : events.length ≤ k
  result : Result st c out

theorem Done.weaken {j : Nat} (r : Done st c env fpcr k es out) (larger : k ≤ j) :
    Done st c env fpcr j es out := ⟨r.path,r.allowed,Nat.le_trans r.bound larger,r.result⟩

theorem Restoring.complete (p : Checked c env fpcr k es u)
    (h : Restoring st c u off)
    (r : FinishRun off (state := u) c env es.length f out) :
    Done st c env fpcr (k + 16) (es ++ f) out := by
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      out.mem.cells p = u.mem.cells p := (r.cells p hit).symm
  have value := h.value.after (Preserved.of_cells c eq) r.status
  have unchanged (p : Address) (hit : (scope rom base s size).protected p)
      (away : ¬(scope rom base s size).exclusive p) : out.mem.cells p = s.mem.cells p :=
    (eq p hit).trans (h.intact.shared p (hit.resolve_right away))
  have result : Result st c out := by
    have before : FixedCPU s u := ⟨h.resume.x18,h.resume.vectors,h.resume.fpsr,h.resume.thread⟩
    have fixed := before.trans r.platform
    exact ⟨value,value.space,r.pc,r.live,⟨finish_nonvolatile r fixed,r.stack,
      fixed.vectors,fixed.fpsr,fixed.tls⟩,unchanged⟩
  have final : f.length ≤ 16 := by rw [r.trace];exact (by decide : 7 ≤ 16)
  refine ⟨⟨es,f,u,rfl,p.path,lift_schedule r.scheduled _⟩,?_,?_,result⟩
  · exact fun e hit => (List.mem_append.mp hit).elim (p.allowed e) (r.safe e)
  · rw [List.length_append]
    exact Nat.add_le_add p.bound final

theorem Restoring.exit (p : Checked c env fpcr k es u) (h : Restoring st c u off) :
    ∃ events out, Done st c env fpcr (k + 16) events out := by
  obtain ⟨out,f,run⟩ :=
    h.intact.finish c h.resume env es.length h.site h.pc
  exact ⟨_,_,h.complete p run⟩

#print axioms Restoring.exit

end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
