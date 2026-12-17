import Proofs.KzgComputeKzgProof.X86OpeningPair
import Proofs.KzgComputeKzgProof.X86DecodeEffect
import Proofs.KzgComputeKzgProof.X86WriteEffect
import Proofs.KzgComputeKzgProof.X86PointBranch
import Proofs.KzgComputeKzgProof.X86LaunchDecode
import Proofs.KzgComputeKzgProof.X86LaunchCompress
import Proofs.KzgComputeKzgProof.X86LaunchEncode
import Proofs.KzgComputeKzgProof.X86LaunchOpening
import Proofs.KzgComputeKzgProof.X86EncodePair
import Proofs.KzgComputeKzgProof.X86ADXEncodePair
import Proofs.KzgComputeKzgProof.X86Pair
import Proofs.KzgComputeKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.X86_64

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

def parserBound : Nat := 512 * 4096 + 22

inductive History {profile : Profile} {base : Val} {s : Cpu} {size : Nat}
    (c : Invocation rom profile base s size) (env : Environment c) : Trace → Cpu → Prop where
  | start {u} (first : Entered c env u)
      : History c env (opening s) u
  | wrap {es f u out} (prev : History c env es u)
      (edge : Step (c := c) env es.length u f out)
      : History c env (es ++ f) out
  | parse {es f u out} (prev : History c env es u)
      {h : AtCall c u} {args : ParseArgs base s u size}
      (run : ParseRun h args env es.length f out)
      : History c env (es ++ f) out
  | decode {es f u out} (prev : History c env es u)
      {e : Decoding c u}
      (run : DecodeRun e env es.length f out)
      : History c env (es ++ f) out
  | compute {es f u out} (prev : History c env es u)
      {st : EthLib.Cryptography.Kzg.TrustedSetup} {e : Opening c st u}
      (run : OpeningRun e env es.length f out)
      : History c env (es ++ f) out
  | write {es f u out} (prev : History c env es u)
      {e : Writing c u}
      (run : WriteRun e env es.length f out)
      : History c env (es ++ f) out
  | compress {es f u out} (prev : History c env es u)
      {e : Encoding c u}
      (variant : profile = .baseline)
      (run : Encoded e env es.length f out)
      : History c env (es ++ f) out
  | compressADX {es f u out} (prev : History c env es u)
      {e : ADX.Encoding c u}
      (variant : profile = .sha)
      (run : ADX.Encoded e env es.length f out)
      : History c env (es ++ f) out

structure Checked {profile : Profile} {base : Val} {s : Cpu} {size : Nat}
    (c : Invocation rom profile base s size) (env : Environment c) (k : Nat)
    (es : Trace) (u : Cpu) : Prop where
  path : History c env es u
  allowed : Allowed rom profile base s size es
  bound : es.length ≤ k

variable {profile : Profile} {base : Val} {s u out : Cpu} {size k : Nat}
    {c : Invocation rom profile base s size} {env : Environment c} {es f : Trace}

theorem opening_bound (c : Invocation rom profile base s size) : (opening s).length ≤ 32 := by
  rw [opening,enter_trace _ c.live]
  exact (by decide : 18 ≤ 32)

theorem Entered.history (first : Entered c env u) :
    Checked c env 32 (opening s) u :=
  ⟨.start first,first.run.access,opening_bound c⟩

theorem Checked.add {j : Nat} (p : Checked c env k es u)
    (path : History c env (es ++ f) out) (access : Allowed rom profile base s size f)
    (limit : f.length ≤ j)  :
    Checked c env (k + j) (es ++ f) out :=
  ⟨path,fun event h => (List.mem_append.mp h).elim (p.allowed event) (access event),
    by rw [List.length_append];exact Nat.add_le_add p.bound limit⟩

theorem Checked.step (p : Checked c env k es u)
    (edge : Step (c := c) env es.length u f out) (limit : f.length ≤ 8) :
    Checked c env (k + 8) (es ++ f) out :=
  p.add (.wrap p.path edge) edge.access limit

theorem Checked.parse (p : Checked c env k es u)
    {h : AtCall c u} {args : ParseArgs base s u size}
    (run : ParseRun h args env es.length f out) : Checked c env (k + parserBound) (es ++ f) out :=
  p.add (.parse p.path run) run.allowed run.bound

theorem Checked.decode (p : Checked c env k es u)
    {e : Decoding c u}
    (run : DecodeRun e env es.length f out)
    {j : Nat} (bound : f.length ≤ j) : Checked c env (k + j) (es ++ f) out :=
  p.add (.decode p.path run) run.allowed bound

theorem Checked.compute (p : Checked c env k es u)
    {st : EthLib.Cryptography.Kzg.TrustedSetup} {e : Opening c st u}
    (run : OpeningRun e env es.length f out)
    {j : Nat} (bound : f.length ≤ j) : Checked c env (k + j) (es ++ f) out :=
  p.add (.compute p.path run) run.allowed bound

theorem Checked.write (p : Checked c env k es u)
    {e : Writing c u}
    (run : WriteRun e env es.length f out)
    {j : Nat} (bound : f.length ≤ j) : Checked c env (k + j) (es ++ f) out :=
  p.add (.write p.path run) run.allowed bound

theorem Checked.compress (p : Checked c env k es u)
    {e : Encoding c u}
    (variant : profile = .baseline)
    (run : Encoded e env es.length f out)
    {j : Nat} (bound : f.length ≤ j) : Checked c env (k + j) (es ++ f) out :=
  p.add (.compress p.path variant run) run.allowed bound

theorem Checked.compressADX (p : Checked c env k es u)
    {e : ADX.Encoding c u}
    (variant : profile = .sha)
    (run : ADX.Encoded e env es.length f out)
    {j : Nat} (bound : f.length ≤ j) : Checked c env (k + j) (es ++ f) out :=
  p.add (.compressADX p.path variant run) run.allowed bound

#print axioms Checked.compress

end Crypto.Kzg.ComputeKzgProof.X86_64
