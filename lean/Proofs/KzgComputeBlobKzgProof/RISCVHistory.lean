import Proofs.KzgComputeBlobKzgProof.RISCVHashReturn
import Proofs.KzgComputeBlobKzgProof.RISCVValidateTest
import Proofs.KzgComputeBlobKzgProof.RISCVHashLaunch
import Proofs.KzgComputeBlobKzgProof.RISCVBranch
import Proofs.KzgComputeBlobKzgProof.RISCVMark
import Proofs.KzgComputeBlobKzgProof.RISCVOpeningPair
import Proofs.KzgComputeBlobKzgProof.RISCVLaunchCompress
import Proofs.KzgComputeBlobKzgProof.RISCVLaunchOpening
import Proofs.KzgComputeBlobKzgProof.RISCVEncodePair
import Proofs.KzgComputeBlobKzgProof.RISCVPair
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort

def parserBound : Nat := 2048 * 4096 + 36

abbrev Record := List Crypto.KzgValidateG1.RISCV64.Event

def record (es : Trace) : Record := es.map .baseline

def validateBound : Nat := Crypto.KzgValidateG1.RISCV64.instructionBound

def hashBound : Nat := Crypto.Kzg.Challenge.RISCV64.stepBound

inductive History (image : HashImage) {base : Addr} {s : CPU} {size : Nat}
    (c : Invocation rom base s size) (env : Environment rom base s size) : Record → Machine → CPU → Prop where
  | start {n u} (first : Entered c env n u)
      : History image c env (record (opening s)) n u
  | wrap {es f m n u out} (prev : History image c env es m u)
      (edge : Step env es.length m u f n out)
      : History image c env (es ++ record f) n out
  | validate {es f m n u out} (prev : History image c env es m u)
      {load : ValidationLoad c} {h : AtCall c u} {args : ValidateArgs base s u size}
      (run : ValidateRun (m := m) load h args env es.length f n out)
      : History image c env (es ++ f) n out
  | parse {es f m n u out} (prev : History image c env es m u)
      {h : AtCall c u} {args : ParseArgs base s u size}
      {board : ScalarBoard m} {initial : StateAgrees m u}
      (run : ParseRun h args env es.length board initial f n out)
      : History image c env (es ++ record f) n out
  | hash {es f m n u out} (prev : History image c env es m u)
      {load : HashLoad image c} {a : Hashing c u}
      (run : HashRun (m := m) load a env es.length f n out)
      : History image c env (es ++ record f) n out
  | compute {es f m n u out} (prev : History image c env es m u)
      {st : EthLib.Cryptography.Kzg.TrustedSetup} {e : Opening c st u}
      {board : ScalarBoard m} {initial : StateAgrees m u}
      (run : OpeningRun e env es.length board initial f n out)
      : History image c env (es ++ record f) n out
  | compress {es f m n u out} (prev : History image c env es m u)
      {e : Encoding c u}
      {board : ScalarBoard m} {initial : StateAgrees m u}
      (run : Encoded e env es.length board initial f n out)
      : History image c env (es ++ record f) n out

structure Checked (image : HashImage) {base : Addr} {s : CPU} {size : Nat}
    (c : Invocation rom base s size) (env : Environment rom base s size) (k : Nat)
    (es : Record) (m : Machine) (u : CPU) : Prop where
  path : History image c env es m u
  allowed : ∀ e ∈ es, e.owned (scope rom base s size)
  bound : es.length ≤ k
  state : StateAgrees m u
  system : SystemRegistersAgree env.machine m

variable {image : HashImage} {base : Addr} {s u out : CPU} {size k : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {m n : Machine} {es f : Record}

theorem record_length (xs : Trace) : (record xs).length = xs.length := by
  simp [record]

theorem opening_bound (c : Invocation rom base s size) : (opening s).length ≤ 32 := by
  rw [opening,first_trace]
  change (List.length _) ≤ 32
  exact of_decide_eq_true rfl

theorem Entered.history (image : HashImage) (first : Entered c env m u) :
    Checked image c env 32 (record (opening s)) m u := by
  refine ⟨.start first,?_,by rw [record_length];exact opening_bound c,first.run.state,first.run.system⟩
  intro e member a hit
  obtain ⟨zs,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hit
  exact first.run.access zs mem b hb

theorem Checked.add {j : Nat} (p : Checked image c env k es m u)
    (path : History image c env (es ++ f) n out) (access : ∀ e ∈ f, e.owned (scope rom base s size))
    (limit : f.length ≤ j) (alive : StateAgrees n out) (system : SystemRegistersAgree m n) :
    Checked image c env (k + j) (es ++ f) n out :=
  ⟨path,fun event h => (List.mem_append.mp h).elim (p.allowed event) (access event),
    by rw [List.length_append];exact Nat.add_le_add p.bound limit,alive,p.system.trans system⟩

theorem Checked.step {xs : Trace} {j : Nat} (p : Checked image c env k es m u)
    (edge : Step env es.length m u xs n out) (limit : xs.length ≤ j) :
    Checked image c env (k + j) (es ++ record xs) n out := by
  refine p.add (.wrap p.path edge) ?_ (by rw [record_length];exact limit) edge.state edge.system
  intro e member a hit
  obtain ⟨zs,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hit
  exact edge.access zs mem b hb

theorem Checked.validate (p : Checked image c env k es m u)
    {load : ValidationLoad c} {h : AtCall c u} {args : ValidateArgs base s u size}
    (run : ValidateRun (m := m) load h args env es.length f n out) :
    Checked image c env (k + validateBound) (es ++ f) n out :=
  p.add (.validate p.path run) run.allowed run.bound run.path.state run.path.system

theorem Checked.hash {xs : Trace} (p : Checked image c env k es m u)
    {load : HashLoad image c} {a : Hashing c u}
    (run : HashRun (m := m) load a env es.length xs n out) :
    Checked image c env (k + hashBound) (es ++ record xs) n out := by
  refine p.add (.hash p.path run) ?_ (by rw [record_length];exact run.bound) run.agrees.1 run.agrees.2
  intro e member a hit
  obtain ⟨zs,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hit
  exact run.allowed zs mem b hb

theorem Checked.parse {xs : Trace} (p : Checked image c env k es m u)
    {h : AtCall c u} {args : ParseArgs base s u size}
    {board : ScalarBoard m} {initial : StateAgrees m u}
    (run : ParseRun h args env es.length board initial xs n out) : Checked image c env (k + parserBound) (es ++ record xs) n out := by
  refine p.add (.parse p.path run) ?_ (by rw [record_length];exact run.bound) run.path.2.1 run.path.2.2
  intro e member a hit
  obtain ⟨zs,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hit
  exact run.allowed zs mem b hb

theorem Checked.compute {xs : Trace} (p : Checked image c env k es m u)
    {st : EthLib.Cryptography.Kzg.TrustedSetup} {e : Opening c st u}
    {board : ScalarBoard m} {initial : StateAgrees m u}
    (run : OpeningRun e env es.length board initial xs n out)
    {j : Nat} (bound : xs.length ≤ j) : Checked image c env (k + j) (es ++ record xs) n out := by
  refine p.add (.compute p.path run) ?_ (by rw [record_length];exact bound) run.agrees run.system
  intro e member a hit
  obtain ⟨zs,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hit
  exact run.allowed zs mem b hb

theorem Checked.compress {xs : Trace} (p : Checked image c env k es m u)
    {e : Encoding c u}
    {board : ScalarBoard m} {initial : StateAgrees m u}
    (run : Encoded e env es.length board initial xs n out)
    {j : Nat} (bound : xs.length ≤ j) : Checked image c env (k + j) (es ++ record xs) n out := by
  refine p.add (.compress p.path run) ?_ (by rw [record_length];exact bound) run.agrees run.system
  intro e member a hit
  obtain ⟨zs,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hit
  exact run.allowed zs mem b hb

#print axioms Checked.compress

end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
