import Proofs.BlsPairingCheck.X86Issue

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
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.Poly1305.X86_64 (saveWord)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

omit [FeatureProfile] in
theorem issued_limit (s : X86.Cpu) : (issued s).length ≤ 3 :=
  (by decide : 3 ≤ 3)

theorem Cursor.issued_public (h : Related start other) (a : Cursor start auth l 1547 i n k s) (b : Cursor other rights l 1547 i n k t) :
    issued s = issued t := by
  obtain ⟨pc,sp⟩ := Cursor.common h a b
  have r := a.ptrs.output
  have m := b.ptrs.output
  have ls := a.active.live
  have lt := b.active.live
  simp only [issued,publish,observations]
  rw [step_setcc_reg .e .rax ls,step_setcc_reg .e .rax lt,
    step_movx .zero .d .b .rax .rax (by exact ls),step_movx .zero .d .b .rax .rax (by exact lt)]
  simp (config := {decide := true}) [observed,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    saveWord,fromReg,Ea.addr,Ea.offset,Regs.get_set_ne,r,m,pc]

#print axioms issued_limit
#print axioms Cursor.issued_public

end Crypto.BlsPairingCheck.X86_64
