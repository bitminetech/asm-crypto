import Proofs.KzgComputeCellsAndKzgProofs.ARMGate
import Proofs.KzgComputeCellsAndKzgProofs.ARMPair
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Arm64 (State)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

abbrev FramedPhase {base : Word} {s : State} {size : Nat} (env : Environment rom base s size)
    (fpcr : BitVec 32) (tick : Nat) (before : State) (events : Trace) (after : State) :=
  FramedSchedule (imageAt base) env modelStep (modelEnvironment env) tick ⟨before,fpcr⟩ events ⟨after,fpcr⟩

def parserBound : Nat := 276 * 4096 + 21

inductive History {base : Word} {s : State} {size : Nat}
    (c : Invocation rom base s size) (env : Environment rom base s size) (fpcr : BitVec 32) : Trace → State → Prop where
  | start {u} (first : Entered c env u)
      (framed : FramedPhase env fpcr 0 s (opening s) u)
      : History c env fpcr (opening s) u
  | wrap {es f u out} (prev : History c env fpcr es u)
      (edge : Step env es.length u f out)
      (framed : FramedPhase env fpcr es.length u f out)
      : History c env fpcr (es ++ f) out
  | parse {es f u out} (prev : History c env fpcr es u)
      {h : AtCall c u} {args : ParseArgs base s u size}
      (run : ParseRun h args env es.length f out)
      (framed : FramedSchedule (Crypto.Kzg.BlobToPoly.ARM64.imageAt (parseBase base)) (parseEnv h args env es.length)
        modelStep (modelEnvironment (parseEnv h args env es.length)) 0 ⟨u,fpcr⟩ f ⟨out,fpcr⟩)
      : History c env fpcr (es ++ f) out
  | coeff {es f inner u out limit} (prev : History c env fpcr es u)
      {h : AtCall c u} {args : CoeffArgs base s u size} {canonical}
      (run : CoeffRun h args canonical env es.length fpcr limit f inner out)
      : History c env fpcr (es ++ f) out
  | fk20 {es f u out} (prev : History c env fpcr es u)
      {st : EthLib.Cryptography.Kzg.TrustedSetup} {g : Gate c st u}
      (run : Gate.Run g env es.length fpcr f out)
      : History c env fpcr (es ++ f) out

structure Checked {base : Word} {s : State} {size : Nat}
    (c : Invocation rom base s size) (env : Environment rom base s size) (fpcr : BitVec 32) (k : Nat)
    (es : Trace) (u : State) : Prop where
  path : History c env fpcr es u
  allowed : Allowed rom base s size es
  bound : es.length ≤ k

variable {base : Word} {s u out : State} {size k : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {fpcr : BitVec 32} {es f : Trace}

theorem opening_bound (c : Invocation rom base s size) : (opening s).length ≤ 32 := by
  rw [opening,enter_trace _ c.saves c.read_size]
  exact (by decide : 17 ≤ 32)

theorem Entered.history (first : Entered c env u) (fpcr : BitVec 32) :
    Checked c env fpcr 32 (opening s) u :=
  ⟨.start first (lift_schedule first.run.path _),first.run.access,opening_bound c⟩

theorem Checked.add {j : Nat} (p : Checked c env fpcr k es u)
    (path : History c env fpcr (es ++ f) out) (access : Allowed rom base s size f)
    (limit : f.length ≤ j)  :
    Checked c env fpcr (k + j) (es ++ f) out :=
  ⟨path,fun event h => (List.mem_append.mp h).elim (p.allowed event) (access event),
    by rw [List.length_append];exact Nat.add_le_add p.bound limit⟩

theorem Checked.step (p : Checked c env fpcr k es u)
    (edge : Step env es.length u f out) (limit : f.length ≤ 8) :
    Checked c env fpcr (k + 8) (es ++ f) out :=
  p.add (.wrap p.path edge (lift_schedule edge.path _)) edge.access limit

theorem Checked.parse (p : Checked c env fpcr k es u)
    {h : AtCall c u} {args : ParseArgs base s u size}
    (run : ParseRun h args env es.length f out) : Checked c env fpcr (k + parserBound) (es ++ f) out :=
  p.add (.parse p.path run (lift_schedule run.path _)) run.allowed run.bound

theorem Checked.coeff (p : Checked c env fpcr k es u)
    {h : AtCall c u} {args : CoeffArgs base s u size} {canonical} {limit : Nat} {inner : Trace}
    (run : CoeffRun h args canonical env es.length fpcr limit f inner out) : Checked c env fpcr (k + limit) (es ++ f) out :=
  p.add (.coeff p.path run) run.allowed run.bound

theorem Checked.fk20 (p : Checked c env fpcr k es u)
    {st : EthLib.Cryptography.Kzg.TrustedSetup} {g : Gate c st u}
    (run : Gate.Run g env es.length fpcr f out) : Checked c env fpcr (k + Crypto.Kzg.Fk20.ARM64.Session.instructionBound) (es ++ f) out :=
  p.add (.fk20 p.path run) run.allowed run.bound

#print axioms Checked.parse
#print axioms Checked.fk20

end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
