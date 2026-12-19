import Proofs.BlsPairingCheck.X86Cursor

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

inductive Route where
  | enqueue | consume | filled | drain | restart | initial

def Route.offset : Route → Nat
  | .enqueue => 767
  | .consume => 771
  | .filled => 784
  | .drain => 794
  | .restart => 897
  | .initial => 558

def Route.ops : Route → List Instr
  | .enqueue => advance
  | .consume => bump ++ [⟨.jcc .e 10,2⟩]
  | .filled => full ++ [⟨.jcc .ne (-227#64),6⟩]
  | .drain => [test .r15,⟨.jcc .e 110,2⟩]
  | .restart => [clearCount,test .r13,⟨.jcc .ne (-342#64),6⟩]
  | .initial => [test .r13,⟨.jcc .e 342,6⟩]

def Route.target : Route → Nat
  | .enqueue => 771
  | .consume => 794
  | .filled => 567
  | .drain => 909
  | .restart => 567
  | .initial => 909

def Route.trace (r : Route) (s : X86.Cpu) : Trace := observations r.ops s

set_option maxHeartbeats 22000000 in
theorem Route.checked (r : Route) : scalarCheck r.offset r.ops = true := by
  cases ‹FeatureProfile› with | mk fast => cases fast <;> cases r <;> decide +kernel

omit [FeatureProfile] in
theorem Route.limit (r : Route) (s : X86.Cpu) : (r.trace s).length ≤ 3 := by
  cases r
  · exact (by decide : 1 ≤ 3)
  · exact (by decide : 3 ≤ 3)
  · exact (by decide : 2 ≤ 3)
  · exact (by decide : 2 ≤ 3)
  · exact (by decide : 3 ≤ 3)
  · exact (by decide : 2 ≤ 3)

theorem Route.safe (r : Route) (h : Active start auth l s) :
    canonical (start.rip + BitVec.ofNat 64 r.target) = true := by
  have fit : r.target < byteLength (bytes hasADX) := by
    cases ‹FeatureProfile› with | mk fast => cases fast <;> cases r <;> decide +kernel
  exact ((h.placed.execute .wrapper).code r.target fit).1

omit [FeatureProfile] in
theorem Route.grants (r : Route) (s : Cpu) (a : Authority) :
    Crypto.BlsFp12CyclotomicPow.X86_64.Grants a r.ops s := by
  cases r <;> simp [Route.ops,advance,bump,full,clearCount,test,immediate,
    Crypto.BlsFp12CyclotomicPow.X86_64.Grants,observed,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess]

theorem Route.path (r : Route) (h : Active start auth l s)
    (pc : s.rip = start.rip + BitVec.ofNat 64 r.offset)
    (fixed : Preserved s (execute r.ops s)) :
    Path start auth s (r.trace s) (execute r.ops s) :=
  .wrapper (scalar_observations r.checked pc (r.grants s auth) (fixed.live.trans h.live) h.placed)

#print axioms Route.checked
#print axioms Route.limit
#print axioms Route.safe
#print axioms Route.grants
#print axioms Route.path

end Crypto.BlsPairingCheck.X86_64
