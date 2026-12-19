import Proofs.BlsPairingCheck.X86CompareStart
import Proofs.BlsG1Add.X86Scan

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
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)

structure Compared (l : Layout) (i n k : Nat) (s t : X86.Cpu) : Prop where
  fixed : Preserved s t
  same : memory t = memory s
  ptrs : Pointers l i n k t
  pc : t.rip = s.rip + 17#64
  left : t.regs.get .rcx = s.regs.get .rcx + 8#64
  right : t.regs.get .rdx = s.regs.get .rdx + 8#64
  result : t.regs.get .rax = (s.regs.get .rax ||| ((memory s).read64 (s.regs.get .rcx) ^^^ (memory s).read64 (s.regs.get .rdx)))

omit [FeatureProfile] in
theorem compare_step (p : Pointers l i n k s) (live : s.ms = none) :
    Compared l i n k s (execute compareWord s) := by
  have e : BlsG1Add.X86_64.ScanEffect true s (execute compareWord s) :=
    BlsG1Add.X86_64.scan_effect true s live
  refine ⟨⟨?_,e.live.trans live.symm⟩,?_,⟨?_,?_,?_,?_,?_⟩,e.pc,e.left,e.right,?_⟩
  · exact e.stable _ (by decide) (by decide) (by decide) (by decide)
  · exact congrArg Crypto.X86_64.byteView e.memory
  · exact (e.stable .rbp (by decide) (by decide) (by decide) (by decide)).trans p.work
  · exact (e.stable .r12 (by decide) (by decide) (by decide) (by decide)).trans p.output
  · exact (e.stable .r13 (by decide) (by decide) (by decide) (by decide)).trans p.remaining
  · exact (e.stable .r14 (by decide) (by decide) (by decide) (by decide)).trans p.current
  · exact (e.stable .r15 (by decide) (by decide) (by decide) (by decide)).trans p.count
  · rw [e.accumulator]
    simp [BlsG1Add.X86_64.scannedWord,Crypto.X86_64.byteView_read64,memory,BlsMillerLoop.X86_64.memory]

omit [FeatureProfile] in
theorem Comparing.next (h : Comparing l a j s) (e : Compared l i n k s t)
    : Comparing l a (j+1) t := by
  constructor
  · rw [e.left,h.left]
    exact word_next _ _
  · rw [e.right,h.right]
    exact word_next _ _
  · rw [e.result,h.value,h.left,h.right,e.same]
    rfl

#print axioms compare_step
#print axioms Comparing.next

end Crypto.BlsPairingCheck.X86_64
