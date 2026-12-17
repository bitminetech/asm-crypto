import Proofs.KzgComputeKzgProof.ARMHistory
import Proofs.KzgComputeKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.ARM64

variable {rom : Crypto.Baseline.Region → Prop}
open EthLib.Cryptography.Kzg (TrustedSetup KZGProof)
open Crypto.BlsFpNeg.ARM64 (readWords)
variable {st : TrustedSetup}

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

def delivered (s u : State) (size : Nat) : KZGProof × Vector UInt8 32 :=
  (⟨(readWords u.mem (buffers s size).output.base).bytes⟩,Crypto.ChaCha20.readBytes u.mem (buffers s size).answer.base 32)

theorem Preserved.delivered_eq (h : Preserved c u v) :
    delivered s v size = delivered s u size := by
  have same : readWords v.mem (buffers s size).output.base =
      readWords u.mem (buffers s size).output.base := by
    apply Crypto.BlsFp2Mul.read_field_agree _ c.mapping.output
    exact fun p hp => h.output p (.inl hp)
  have y : Crypto.ChaCha20.readBytes v.mem (buffers s size).answer.base 32 =
      Crypto.ChaCha20.readBytes u.mem (buffers s size).answer.base 32 := by
    rw [← ExtendedCells.serialized,← ExtendedCells.serialized]
    apply congrArg
    exact BatchInverse.scalar_same (a := (buffers s size).answer) c.mapping.answer rfl
      (fun p hp => (h.output p (.inr hp)))
  unfold delivered
  rw [same,y]

def answer (u : State) (s : State) (size : Nat) :=
  (u.readReg64 .x0,if u.readReg64 .x0 = 0 then some (delivered s u size) else none)

structure Value (c : Invocation rom base s size) (st : TrustedSetup) (u : State) : Prop where
  exactResult : reference size st (source s) (inputZ s) = answer u s size
  failure : u.readReg64 .x0 ≠ 0 → OutputSame c u

theorem Value.after (v₀ : Value c st u) (same : Preserved c u v) (status : v.readReg64 .x0 = u.readReg64 .x0) :
    Value c st v := by
  constructor
  · rw [v₀.exactResult,answer,answer,status,same.delivered_eq]
  · intro bad
    exact same.same (v₀.failure (status ▸ bad))

theorem Value.space (v₀ : Value c st u) (fit : required ≤ size) : u.readReg64 .x0 ≠ 1 := by
  have fst : (reference size st (source s) (inputZ s)).1 = u.readReg64 .x0 := congrArg Prod.fst v₀.exactResult
  rw [← fst,reference,if_neg (Nat.not_lt.mpr fit)]
  split <;> dsimp only <;> decide

structure Result (c : Invocation rom base s size) (st : TrustedSetup) (out : State) : Prop extends Value c st out where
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




structure Restoring (c : Invocation rom base s size) (st : TrustedSetup) (u : State) (off : Nat) : Prop where
  intact : Intact c u
  resume : Resume s s u
  pc : u.pc = base + BitVec.ofNat 64 off
  site : off = 172 ∨ off = 204
  value : Value c st u

def Execution (c : Invocation rom base s size) (env : Environment rom base s size) (fpcr : BitVec 32) (events : Trace) (out : State) :=
  ∃ es f u, events = es ++ f ∧ History c env fpcr es u ∧
    FramedPhase env fpcr es.length u f out

structure Done (c : Invocation rom base s size) (st : TrustedSetup) (env : Environment rom base s size) (fpcr : BitVec 32) (k : Nat)
    (events : Trace) (out : State) : Prop where
  path : Execution c env fpcr events out
  allowed : Allowed rom base s size events
  bound : events.length ≤ k
  result : Result c st out

theorem Done.weaken {j : Nat} (r : Done c st env fpcr k es out) (larger : k ≤ j) :
    Done c st env fpcr j es out := ⟨r.path,r.allowed,Nat.le_trans r.bound larger,r.result⟩

theorem Restoring.complete (p : Checked c env fpcr k es u)
    (h : Restoring c st u off)
    (r : FinishRun off (state := u) c env es.length f out) :
    Done c st env fpcr (k + 16) (es ++ f) out := by
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      out.mem.cells p = u.mem.cells p := (r.cells p hit).symm
  have value := h.value.after (Preserved.of_cells c eq) r.status
  have unchanged (p : Address) (hit : (scope rom base s size).protected p)
      (away : ¬(scope rom base s size).exclusive p) : out.mem.cells p = s.mem.cells p :=
    (eq p hit).trans (h.intact.shared p (hit.resolve_right away))
  have result : Result c st out := by
    have before : FixedCPU s u := ⟨h.resume.x18,h.resume.vectors,h.resume.fpsr,h.resume.thread⟩
    have fixed := before.trans r.platform
    exact ⟨value,value.space,r.pc,r.live,⟨finish_nonvolatile r fixed,r.stack,
      fixed.vectors,fixed.fpsr,fixed.tls⟩,unchanged⟩
  have final : f.length ≤ 16 := by rw [r.trace];exact (by decide : 7 ≤ 16)
  refine ⟨⟨es,f,u,rfl,p.path,lift_schedule r.scheduled _⟩,?_,?_,result⟩
  · exact fun e hit => (List.mem_append.mp hit).elim (p.allowed e) (r.safe e)
  · rw [List.length_append]
    exact Nat.add_le_add p.bound final

theorem Restoring.exit (p : Checked c env fpcr k es u) (h : Restoring c st u off) :
    ∃ events out, Done c st env fpcr (k + 16) events out := by
  obtain ⟨out,f,run⟩ :=
    h.intact.finish c h.resume env es.length h.site h.pc
  exact ⟨_,_,h.complete p run⟩

#print axioms Restoring.exit

end Crypto.Kzg.ComputeKzgProof.ARM64
