import Proofs.KzgComputeBlobKzgProof.ARMHashReturn
import Proofs.KzgComputeBlobKzgProof.ARMValidateTest
import Proofs.KzgComputeBlobKzgProof.ARMHashLaunch
import Proofs.KzgComputeBlobKzgProof.ARMBranch
import Proofs.KzgComputeBlobKzgProof.ARMMark
import Proofs.KzgComputeBlobKzgProof.ARMOpeningPair
import Proofs.KzgComputeBlobKzgProof.ARMLaunchCompress
import Proofs.KzgComputeBlobKzgProof.ARMLaunchOpening
import Proofs.KzgComputeBlobKzgProof.ARMEncodePair
import Proofs.KzgComputeBlobKzgProof.ARMPair
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

variable {rom : Crypto.Baseline.Region → Prop}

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

abbrev Record := Trace

def record (es : Trace) : Record := es

def validateBound : Nat := Crypto.KzgValidateG1.ARM64.instructionBound

open Crypto.Kzg.Challenge.ARM64 (address)

noncomputable def hashBound (image : HashImage) (base : Word) (s : State) (size : Nat) : Nat :=
  Crypto.Kzg.Challenge.ARM64.stepBound + Crypto.Kzg.Challenge.ARM64.Accelerated.budget (address image (hashBase base) .hash)
    (localStack s - 96#64) ((buffers s size).transcript.base + 8#64) (hashBase base + 180#64)

inductive History (image : HashImage) {base : Word} {s : State} {size : Nat}
    (c : Invocation rom base s size) (env : Environment rom base s size) (fpcr : BitVec 32) : Record → State → Prop where
  | start {u} (first : Entered c env u)
      (framed : FramedPhase env fpcr 0 s (opening s) u)
      : History image c env fpcr (record (opening s)) u
  | wrap {es f u out} (prev : History image c env fpcr es u)
      (edge : Step env es.length u f out)
      (framed : FramedPhase env fpcr es.length u f out)
      : History image c env fpcr (es ++ record f) out
  | validate {es f u out} (prev : History image c env fpcr es u)
      {load : ValidationLoad c} {h : AtCall c u} {args : ValidateArgs base s u size}
      (run : ValidateRun load h args env es.length f out)
      (framed : FramedSchedule (Crypto.KzgValidateG1.ARM64.imageAt (validateBase base)) (validationEnv load h args env es.length)
        modelStep (modelEnvironment (validationEnv load h args env es.length)) 0 ⟨u,fpcr⟩ f ⟨out,fpcr⟩)
      : History image c env fpcr (es ++ f) out
  | parse {es f u out} (prev : History image c env fpcr es u)
      {h : AtCall c u} {args : ParseArgs base s u size}
      (run : ParseRun h args env es.length f out)
      (framed : FramedSchedule (Crypto.Kzg.BlobToPoly.ARM64.imageAt (parseBase base)) (parseEnv h args env es.length)
        modelStep (modelEnvironment (parseEnv h args env es.length)) 0 ⟨u,fpcr⟩ f ⟨out,fpcr⟩)
      : History image c env fpcr (es ++ record f) out
  | hash {es f u out} (prev : History image c env fpcr es u)
      {load : HashLoad image c} {a : Hashing c u}
      (run : HashRun load a env fpcr es.length f out)
      : History image c env fpcr (es ++ record f) out
  | compute {es f u out} (prev : History image c env fpcr es u)
      {st : EthLib.Cryptography.Kzg.TrustedSetup} {e : Opening c st u}
      (run : OpeningRun e env es.length f out)
      (framed : FramedSchedule (Crypto.Kzg.ProofImpl.ARM64.imageAt (openingBase base)) (e.context env es.length)
        modelStep (modelEnvironment (e.context env es.length)) 0 ⟨u,fpcr⟩ f ⟨out,fpcr⟩)
      : History image c env fpcr (es ++ record f) out
  | compress {es f u out} (prev : History image c env fpcr es u)
      {e : Encoding c u}
      (run : Encoded e env es.length f out)
      (framed : FramedSchedule (Crypto.BlsG1Compress.ARM64.imageAt (compressBase base)) (e.context env es.length)
        modelStep (modelEnvironment (e.context env es.length)) 0 ⟨u,fpcr⟩ f ⟨out,fpcr⟩)
      : History image c env fpcr (es ++ record f) out

structure Checked (image : HashImage) {base : Word} {s : State} {size : Nat}
    (c : Invocation rom base s size) (env : Environment rom base s size) (fpcr : BitVec 32) (k : Nat)
    (es : Record) (u : State) : Prop where
  path : History image c env fpcr es u
  allowed : Allowed rom base s size es
  bound : es.length ≤ k

variable {image : HashImage} {base : Word} {s u out : State} {size k : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {fpcr : BitVec 32} {es f : Record}

theorem opening_bound (c : Invocation rom base s size) : (opening s).length ≤ 32 := by
  rw [opening,enter_trace _ c.saves c.read_size]
  change (List.length _) ≤ 32
  exact of_decide_eq_true rfl

theorem Entered.history (image : HashImage) (first : Entered c env u) (fpcr : BitVec 32) :
    Checked image c env fpcr 32 (opening s) u :=
  ⟨.start first (lift_schedule first.run.path _),first.run.access,opening_bound c⟩

theorem Checked.add {j : Nat} (p : Checked image c env fpcr k es u)
    (path : History image c env fpcr (es ++ f) out) (access : Allowed rom base s size f)
    (limit : f.length ≤ j)  :
    Checked image c env fpcr (k + j) (es ++ f) out :=
  ⟨path,fun event h => (List.mem_append.mp h).elim (p.allowed event) (access event),
    by rw [List.length_append];exact Nat.add_le_add p.bound limit⟩

theorem Checked.step {xs : Trace} {j : Nat} (p : Checked image c env fpcr k es u)
    (edge : Step env es.length u xs out) (limit : xs.length ≤ j) :
    Checked image c env fpcr (k + j) (es ++ record xs) out := by
  exact p.add (.wrap p.path edge (lift_schedule edge.path _)) edge.access limit

theorem Checked.validate (p : Checked image c env fpcr k es u)
    {load : ValidationLoad c} {h : AtCall c u} {args : ValidateArgs base s u size}
    (run : ValidateRun load h args env es.length f out) :
    Checked image c env fpcr (k + validateBound) (es ++ f) out :=
  p.add (.validate p.path run (lift_schedule run.path _)) run.allowed run.bound

theorem Checked.hash {xs : Trace} (p : Checked image c env fpcr k es u)
    {load : HashLoad image c} {a : Hashing c u}
    (run : HashRun load a env fpcr es.length xs out) :
    Checked image c env fpcr (k + hashBound image base s size) (es ++ record xs) out := by
  have limit := run.bound
  rw [Crypto.Kzg.Challenge.ARM64.fullBound,Crypto.Kzg.Challenge.ARM64.scratchData,a.args.stack,a.args.work] at limit
  exact p.add (.hash p.path run) run.allowed limit

theorem Checked.parse {xs : Trace} (p : Checked image c env fpcr k es u)
    {h : AtCall c u} {args : ParseArgs base s u size}
    (run : ParseRun h args env es.length xs out) : Checked image c env fpcr (k + parserBound) (es ++ record xs) out :=
  p.add (.parse p.path run (lift_schedule run.path _)) run.allowed run.bound

theorem Checked.compute {xs : Trace} (p : Checked image c env fpcr k es u)
    {st : EthLib.Cryptography.Kzg.TrustedSetup} {e : Opening c st u}
    (run : OpeningRun e env es.length xs out)
    {j : Nat} (bound : xs.length ≤ j) : Checked image c env fpcr (k + j) (es ++ record xs) out :=
  p.add (.compute p.path run (lift_schedule run.path _)) run.allowed bound

theorem Checked.compress {xs : Trace} (p : Checked image c env fpcr k es u)
    {e : Encoding c u}
    (run : Encoded e env es.length xs out)
    {j : Nat} (bound : xs.length ≤ j) : Checked image c env fpcr (k + j) (es ++ record xs) out :=
  p.add (.compress p.path run (lift_schedule run.path.1 _)) run.allowed bound

#print axioms Checked.compress

end Crypto.Kzg.ComputeBlobKzgProof.ARM64
