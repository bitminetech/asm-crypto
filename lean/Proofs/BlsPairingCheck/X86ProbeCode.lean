import Proofs.BlsPairingCheck.X86EnqueueRun
import Proofs.BlsPairingCheck.Probe

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations Grants)
open Crypto.KzgBitReversal.X86_64 (immediate)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

variable {q : Probe} {j : Nat} {a : Word}

def probeAt : Probe → Nat
  | .left => 567
  | .right => 624
  | .tail => 1073

def readAt : Probe → Nat
  | .left => 573
  | .right => 633
  | .tail => 1082

def compareAt : Probe → Nat
  | .left => 615
  | .right => 717
  | .tail => 1544

def probeCount : Probe → Nat
  | .left => 6
  | .right => 12
  | .tail => 66

def probeStart : Probe → List Instr
  | .left => (zero .r14 96 4 6).take 2
  | .right => (zero .r14 336 7 12).take 2
  | .tail => (zero .rbp 624 7 66).take 2

def probeFinish : Probe → List Instr
  | .left => [test .rax] ++ [⟨.jcc .e 147,6⟩]
  | .right => [test .rax] ++ [⟨.jcc .e 49,2⟩]
  | .tail => [test .rax]

def probeNext (q : Probe) (zero : Bool) : Nat :=
  match q with
  | .left => if zero then 771 else 624
  | .right => if zero then 771 else 722
  | .tail => 1547

def probeWords (n : Nat) := (List.replicate n testWord).flatten

omit [FeatureProfile] in
theorem probe_succ (j : Nat) : probeWords (j+1) = probeWords j ++ testWord := by
  simp only [probeWords,List.replicate_succ',List.flatten_append,List.flatten_cons,List.flatten_nil,
    List.append_nil]

set_option maxHeartbeats 36000000 in
theorem probe_checked (q : Probe) :
    scalarCheck (probeAt q) (probeStart q) = true ∧
    scalarCheck (readAt q) (probeWords (probeCount q)) = true ∧
    scalarCheck (compareAt q) (probeFinish q) = true := by
  cases ‹FeatureProfile› with | mk fast => cases fast <;> cases q <;> decide +kernel

theorem Active.skip_target (h : Active start auth l s) :
    canonical (start.rip + 771#64) = true := by
  have fit : 771 < byteLength (bytes hasADX) := by
    cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel
  exact ((h.placed.execute .wrapper).code 771 fit).1

#print axioms probe_succ
#print axioms probe_checked
#print axioms Active.skip_target

end Crypto.BlsPairingCheck.X86_64
