import Proofs.BlsMillerLoop.X86SweepKeep
import Proofs.BlsMillerLoop.PassFrame

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord observations Grants)
open Crypto.Baseline (Authority)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.X86_64 (byteView_write64 byteView_read64)

def remaining (s : X86.Cpu) := counter s

structure OnRow (b : Buffers) (i : Nat) (s : X86.Cpu) : Prop where
  position : s.regs.get .r15 = b.row i
  left : remaining s = BitVec.ofNat 64 (b.count - i)

variable {s t : X86.Cpu} {b : Buffers} {k : Stack} {base : Word} {phase : Sweep} {i : Nat}

theorem counter_kept (impact : Impact b k (memory s) (memory t))
    (top : s.regs.get .rsp = k.body) (sp : t.regs.get .rsp = s.regs.get .rsp)
    (fits : k.fits) (room : 8 ≤ k.own) : counter t = counter s := by
  rw [counter,counter,sp,top,byteView_read64,byteView_read64]
  apply read64_eq_of_cells
  intro j
  exact impact.saved _ (caller_region_contains_offset _ (Stack.local_valid fits) j.val
    (Nat.lt_of_lt_of_le j.isLt room))

theorem counter_grants {auth : Authority}
    (access : BlsMillerLoop.Access b k.full (CanRead auth) (CanWrite auth))
    (top : s.regs.get .rsp = k.body) (fits : k.fits) (room : 8 ≤ k.own) :
    (∀ j < 8, CanRead auth (s.regs.get .rsp + BitVec.ofNat 64 j)) ∧
    (∀ j < 8, CanWrite auth (s.regs.get .rsp + BitVec.ofNat 64 j)) := by
  rw [top]
  have hit (j : Nat) (hj : j < 8) := Stack.local_in fits _
    (caller_region_contains_offset _ (Stack.local_valid fits) j (Nat.lt_of_lt_of_le hj room))
  exact ⟨fun j hj => access.reads _ (.inr (.inr (.inr (hit j hj)))),
    fun j hj => access.writes _ (.inr (.inr (.inl (hit j hj))))⟩

theorem OnRow.keep (h : OnRow b i s) (c : Carried s t)
    (impact : Impact b k (memory s) (memory t))
    (top : s.regs.get .rsp = k.body) (sp : t.regs.get .rsp = s.regs.get .rsp)
    (fits : k.fits) (room : 8 ≤ k.own) : OnRow b i t :=
  ⟨c.r15.trans h.position,
    (counter_kept impact top sp fits room).trans h.left⟩

theorem Advanced.onRow (h : Advanced phase base b i s t) : OnRow b (i+1) t :=
  ⟨h.row,h.count⟩

theorem Advanced.write (h : Advanced phase base b i s t)
    (top : s.regs.get .rsp = k.body) (fits : k.fits)
    (room : 8 ≤ k.own) (size : k.link = 8) :
    CounterWrite k (memory s) (memory t) := by
  rw [h.mem]
  intro p away
  rw [SweepMemory,byteView_write64,top]
  apply write64_cells_outside
  have valid := Stack.counter_valid fits (by omega)
  have far := caller_outside_delta _ valid p away
  simp only [Stack.counterArea,size] at far
  exact far

#print axioms counter_kept
#print axioms counter_grants
#print axioms OnRow.keep
#print axioms Advanced.onRow
#print axioms Advanced.write

end Crypto.BlsMillerLoop.X86_64
