import Proofs.BlsPairingCheck.X86ProbeRead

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

def testEvents (s : X86.Cpu) : Trace := observations testWord s

omit [FeatureProfile] in
theorem Reading.step (p : Reading q l i j s) (eff : ReadResult l i n k s t)
    : Reading q l i (j+1) t := by
  constructor
  · rw [eff.addr,p.addr]
    exact word_next _ _
  · rw [eff.value,p.value,p.addr,eff.same]
    rfl

omit [FeatureProfile] in
theorem test_bound (s : X86.Cpu) : (testEvents s).length ≤ 5 :=
  (by decide : 2 ≤ 5)

omit [FeatureProfile] in
theorem test_public (h : TestReady auth s) (g : TestReady rights t)
    (pc : s.rip = t.rip) (addr : s.regs.get .rcx = t.regs.get .rcx) :
    testEvents s = testEvents t := by
  simp only [testEvents,testWord,observations]
  rw [step_or_reg_op .q .rax false (.mem (fromReg .rcx)) h.live rfl,
    step_or_reg_op .q .rax false (.mem (fromReg .rcx)) g.live rfl]
  simp [observed,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,pc,addr]

#print axioms Reading.step
#print axioms test_bound
#print axioms test_public

end Crypto.BlsPairingCheck.X86_64
