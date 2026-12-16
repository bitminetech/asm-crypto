import Proofs.KzgComputeChallenge.ARMEncodeNext
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

open Arm64 (State)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.ARM64.Imported (ModeledCPUABI nonvolatile InstructionObservation)
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

variable {base : Word} {s u v out : State} {size k off : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {fpcr : BitVec 32} {es : Record} {f : Trace} {image : HashImage}

open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

def outputBytes (s u : State) (size : Nat) :=
  toLE 32 (readLimbs u.mem (buffers s size).output.base).value

theorem Preserved.bytes (same : Preserved c u v) : outputBytes s v size = outputBytes s u size := by
  unfold outputBytes
  rw [Crypto.Kzg.BlobToPoly.ARM64.read_limbs_same (m := v.mem) (n := u.mem) c.mapping.output
    (by change 32 ≤ 32;decide) same.output]

def answer (u : State) (s : State) (size : Nat) :=
  (u.readReg64 .x0,if u.readReg64 .x0 = 0 then some (outputBytes s u size) else none)

structure Value (c : Invocation rom base s size) (u : State) : Prop where
  exactResult : reference size (inputBlob s) (commitment s) = answer u s size
  failure : u.readReg64 .x0 ≠ 0 → OutputSame c u

theorem Value.after (v₀ : Value c u) (same : Preserved c u v) (status : v.readReg64 .x0 = u.readReg64 .x0) :
    Value c v := by
  constructor
  · rw [v₀.exactResult,answer,answer,status,same.bytes]
  · intro bad
    exact same.same (v₀.failure (status ▸ bad))

theorem Value.space (v₀ : Value c u) (fit : required ≤ size) : u.readReg64 .x0 ≠ 1 := by
  have fst : (reference size (inputBlob s) (commitment s)).1 = u.readReg64 .x0 := congrArg Prod.fst v₀.exactResult
  rw [← fst,pipeline,if_neg (Nat.not_lt.mpr fit)]
  split <;> try split
  all_goals dsimp only <;> decide

structure Result (image : HashImage) (c : Invocation rom base s size) (out : State) : Prop extends Value c out where
  sufficient : required ≤ size → out.readReg64 .x0 ≠ 1
  returns : out.pc = s.readReg64 .lr
  live : out.status = .Running
  abi : Crypto.Kzg.Challenge.ARM64.ProfileABI image s out
  frame : ∀ p, (scope rom base s size).protected p → ¬(scope rom base s size).exclusive p → out.mem.cells p = s.mem.cells p

private theorem finish_nonvolatile {base : Word} {s start out : State} {c : Invocation rom base s size}
    {env : Environment rom base s size} {tick : Nat} {obs : List InstructionObservation}
    (finished : FinishRun off (state := start) c env tick obs out) (fixed : out.readReg64 .x18 = s.readReg64 .x18) :
    nonvolatile out = nonvolatile s := by
  funext i
  obtain ⟨i, bound⟩ := i
  interval_cases i
  · exact fixed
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




structure Restoring (image : HashImage) (c : Invocation rom base s size) (u : State) (off : Nat) : Prop where
  intact : Intact c u
  resume : Resume s (finalOrigin s u) u
  frame : VectorFrame image s u
  pc : u.pc = base + BitVec.ofNat 64 off
  site : off = 156 ∨ off = 188 ∨ off = 220
  value : Value c u

def Execution (image : HashImage) (c : Invocation rom base s size) (env : Environment rom base s size) (fpcr : BitVec 32) (events : Record) (out : State) :=
  ∃ es f u, events = es ++ f ∧ Journey image c env fpcr es u ∧
    FramedPhase env fpcr es.length u f out

structure Done (image : HashImage) (c : Invocation rom base s size) (env : Environment rom base s size) (fpcr : BitVec 32) (k : Nat)
    (events : Record) (out : State) : Prop where
  path : Execution image c env fpcr events out
  allowed : Allowed rom base s size events
  bound : events.length ≤ k
  result : Result image c out

theorem Done.weaken {j : Nat} (r : Done image c env fpcr k es out) (larger : k ≤ j) :
    Done image c env fpcr j es out := ⟨r.path,r.allowed,Nat.le_trans r.bound larger,r.result⟩

theorem Restoring.complete (p : Advanced image c env fpcr k es u)
    (h : Restoring image c u off)
    (r : FinishRun off (state := u) c env es.length f out) :
    Done image c env fpcr (k + 16) (es ++ f) out := by
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      out.mem.cells p = u.mem.cells p := (r.cells p hit).symm
  have value := h.value.after (Preserved.of_cells c eq) r.status
  have unchanged (p : Address) (hit : (scope rom base s size).protected p)
      (away : ¬(scope rom base s size).exclusive p) : out.mem.cells p = s.mem.cells p :=
    (eq p hit).trans (h.intact.shared p (hit.resolve_right away))
  have result : Result image c out := by
    have x18 := r.platform.x18.trans h.resume.x18
    have vec := h.frame.next r.platform.vectors
    exact ⟨value,value.space,r.pc,r.live,⟨finish_nonvolatile r x18,r.stack,
      vec.kept,vec.scalar,r.platform.fpsr.trans h.resume.fpsr,r.platform.tls.trans h.resume.thread⟩,unchanged⟩
  have final : f.length ≤ 16 := by rw [r.trace];exact (by decide : 7 ≤ 16)
  refine ⟨⟨es,f,u,rfl,p.path,lift_schedule r.scheduled _⟩,?_,?_,result⟩
  · exact fun e hit => (List.mem_append.mp hit).elim (p.allowed e) (r.safe e)
  · rw [List.length_append]
    exact Nat.add_le_add p.bound final

theorem Restoring.exit (p : Advanced image c env fpcr k es u) (h : Restoring image c u off) :
    ∃ events out, Done image c env fpcr (k + 16) events out := by
  obtain ⟨out,f,run⟩ :=
    h.intact.finish c h.resume env es.length h.site h.pc
  exact ⟨_,_,h.complete p run⟩

#print axioms Restoring.exit

end Crypto.Kzg.ComputeChallenge.ARM64
