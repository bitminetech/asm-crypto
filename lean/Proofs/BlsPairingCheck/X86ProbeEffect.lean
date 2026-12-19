import Proofs.BlsPairingCheck.X86ProbeStart
import Proofs.BlsG2Double.X86Select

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
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)

structure ReadResult (l : Layout) (i n k : Nat) (s t : X86.Cpu) : Prop where
  fixed : Preserved s t
  same : memory t = memory s
  ptrs : Pointers l i n k t
  pc : t.rip = s.rip + 7#64
  addr : t.regs.get .rcx = s.regs.get .rcx + 8#64
  value : t.regs.get .rax = (s.regs.get .rax ||| (memory s).read64 (s.regs.get .rcx))

theorem test_effect (p : Pointers l i n k s) (live : s.ms = none) :
    ReadResult l i n k s (execute testWord s) := by
  obtain ⟨work,output,remn,cur,num⟩ := p
  change ReadResult l i n k s (execute BlsG2Double.X86_64.testWord s)
  rw [BlsG2Double.X86_64.fold_effect s live]
  refine ⟨⟨?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [Regs.get_set_ne,work,output,remn,cur,num,
    BlsG2Double.X86_64.reduceOne,memory,BlsMillerLoop.X86_64.memory,Crypto.X86_64.byteView_read64]

#print axioms test_effect

end Crypto.BlsPairingCheck.X86_64
