import Proofs.KzgComputeBlobKzgProof.X86HashReturn
import Proofs.KzgComputeBlobKzgProof.X86ValidateTest
import Proofs.KzgComputeBlobKzgProof.X86HashLaunch
import Proofs.KzgComputeBlobKzgProof.X86Branch
import Proofs.KzgComputeBlobKzgProof.X86Mark
import Proofs.KzgComputeBlobKzgProof.X86OpeningPair
import Proofs.KzgComputeBlobKzgProof.X86LaunchCompress
import Proofs.KzgComputeBlobKzgProof.X86LaunchOpening
import Proofs.KzgComputeBlobKzgProof.X86EncodePair
import Proofs.KzgComputeBlobKzgProof.X86ADXEncodePair
import Proofs.KzgComputeBlobKzgProof.X86Pair
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

def parserBound : Nat := 512 * 4096 + 22

abbrev Record := Trace

def record (es : Trace) : Record := es

def validateBound (profile : Profile) : Nat := Crypto.KzgValidateG1.X86_64.instructionBound profile.adx

def hashBound : Nat := Crypto.Kzg.Challenge.X86_64.stepBound

inductive History (image : HashImage) {profile : Profile} {base : Val} {s : Cpu} {size : Nat}
    (c : Invocation rom profile base s size) (env : Environment c) : Record → Cpu → Prop where
  | start {u} (first : Entered c env u)
      : History image c env (record (opening s)) u
  | wrap {es f u out} (prev : History image c env es u)
      (edge : Step (c := c) env es.length u f out)
      : History image c env (es ++ record f) out
  | validate {es f u out} (prev : History image c env es u)
      {load : ValidationLoad c} {h : AtCall c u} {args : ValidateArgs base s u size}
      (run : ValidateRun load h args env es.length f out)
      : History image c env (es ++ f) out
  | parse {es f u out} (prev : History image c env es u)
      {h : AtCall c u} {args : ParseArgs base s u size}
      (run : ParseRun h args env es.length f out)
      : History image c env (es ++ record f) out
  | hash {es f u out} (prev : History image c env es u)
      {load : HashLoad image c} {a : Hashing c u}
      (run : HashRun load a env es.length f out)
      : History image c env (es ++ record f) out
  | compute {es f u out} (prev : History image c env es u)
      {st : EthLib.Cryptography.Kzg.TrustedSetup} {e : Opening c st u}
      (run : OpeningRun e env es.length f out)
      : History image c env (es ++ record f) out
  | compress {es f u out} (prev : History image c env es u)
      {e : Encoding c u}
      (variant : profile = .baseline)
      (run : Encoded e env es.length f out)
      : History image c env (es ++ record f) out
  | compressADX {es f u out} (prev : History image c env es u)
      {e : ADX.Encoding c u}
      (variant : profile = .sha)
      (run : ADX.Encoded e env es.length f out)
      : History image c env (es ++ record f) out

structure Checked (image : HashImage) {profile : Profile} {base : Val} {s : Cpu} {size : Nat}
    (c : Invocation rom profile base s size) (env : Environment c) (k : Nat)
    (es : Record) (u : Cpu) : Prop where
  path : History image c env es u
  allowed : Allowed rom profile base s size es
  bound : es.length ≤ k

variable {image : HashImage} {profile : Profile} {base : Val} {s u out : Cpu} {size k : Nat}
    {c : Invocation rom profile base s size} {env : Environment c} {es f : Record}

theorem opening_bound (c : Invocation rom profile base s size) : (opening s).length ≤ 32 := by
  rw [opening,enter_trace _ c.live]
  change (List.length _) ≤ 32
  exact of_decide_eq_true rfl

theorem Entered.history (image : HashImage) (first : Entered c env u) :
    Checked image c env 32 (opening s) u :=
  ⟨.start first,first.run.access,opening_bound c⟩

theorem Checked.add {j : Nat} (p : Checked image c env k es u)
    (path : History image c env (es ++ f) out) (access : Allowed rom profile base s size f)
    (limit : f.length ≤ j)  :
    Checked image c env (k + j) (es ++ f) out :=
  ⟨path,fun event h => (List.mem_append.mp h).elim (p.allowed event) (access event),
    by rw [List.length_append];exact Nat.add_le_add p.bound limit⟩

theorem Checked.step {xs : Trace} {j : Nat} (p : Checked image c env k es u)
    (edge : Step (c := c) env es.length u xs out) (limit : xs.length ≤ j) :
    Checked image c env (k + j) (es ++ record xs) out := by
  exact p.add (.wrap p.path edge) edge.access limit

theorem Checked.validate (p : Checked image c env k es u)
    {load : ValidationLoad c} {h : AtCall c u} {args : ValidateArgs base s u size}
    (run : ValidateRun load h args env es.length f out) :
    Checked image c env (k + validateBound profile) (es ++ f) out :=
  p.add (.validate p.path run) run.allowed run.bound

theorem Checked.hash {xs : Trace} (p : Checked image c env k es u)
    {load : HashLoad image c} {a : Hashing c u}
    (run : HashRun load a env es.length xs out) :
    Checked image c env (k + hashBound) (es ++ record xs) out := by
  exact p.add (.hash p.path run) run.allowed run.bound

theorem Checked.parse {xs : Trace} (p : Checked image c env k es u)
    {h : AtCall c u} {args : ParseArgs base s u size}
    (run : ParseRun h args env es.length xs out) : Checked image c env (k + parserBound) (es ++ record xs) out :=
  p.add (.parse p.path run) run.allowed run.bound

theorem Checked.compute {xs : Trace} (p : Checked image c env k es u)
    {st : EthLib.Cryptography.Kzg.TrustedSetup} {e : Opening c st u}
    (run : OpeningRun e env es.length xs out)
    {j : Nat} (bound : xs.length ≤ j) : Checked image c env (k + j) (es ++ record xs) out :=
  p.add (.compute p.path run) run.allowed bound

theorem Checked.compress {xs : Trace} (p : Checked image c env k es u)
    {e : Encoding c u}
    (variant : profile = .baseline)
    (run : Encoded e env es.length xs out)
    {j : Nat} (bound : xs.length ≤ j) : Checked image c env (k + j) (es ++ record xs) out :=
  p.add (.compress p.path variant run) run.allowed bound

theorem Checked.compressADX {xs : Trace} (p : Checked image c env k es u)
    {e : ADX.Encoding c u}
    (variant : profile = .sha)
    (run : ADX.Encoded e env es.length xs out)
    {j : Nat} (bound : xs.length ≤ j) : Checked image c env (k + j) (es ++ record xs) out :=
  p.add (.compressADX p.path variant run) run.allowed bound

#print axioms Checked.compress

end Crypto.Kzg.ComputeBlobKzgProof.X86_64
