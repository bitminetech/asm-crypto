import Proofs.BlsPairingCheck.X86Reload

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
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}
open Crypto.BlsMillerLoop.X86_64 (spill Restored)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.BlsClearCofactor.X86_64 (ReturnReady)
open Crypto.BlsMillerLoop.X86_64 (RestoreReads)
open Crypto.X86_64 (savedReg)

structure Outcome (s u : Cpu) (xs : List Pair) : Prop where
  link : u.rip = s.mem.readSize .q (s.regs.get .rsp)
  live : u.ms = none
  stack : u.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, u.regs.get (savedReg i) = s.regs.get (savedReg i)
  value : (memory u).read64 (buffers s).valid = if reference xs then 1 else 0
  frame : Preserves (buffers s) (X86_64.stack s).full (memory s) (memory u)

theorem BeforeReturn.outcome (h : BeforeReturn s auth t xs) (r : Restored s t u) : Outcome s u xs := by
  have mem : memory u = memory t := by unfold memory BlsMillerLoop.X86_64.memory;rw [r.mem]
  exact ⟨r.link,r.live,r.stack,r.saved,
    by rw [mem];exact h.value,by rw [mem];exact h.outside⟩

theorem BeforeReturn.restore (a : ExitData s auth) (h : BeforeReturn s auth t xs) :
    Restored s t (released t) := by
  have z := BlsClearCofactor.X86_64.restore_effect s t (h.ready a)
  exact ⟨z.pc,z.live,z.stack,z.saved,z.memory⟩

theorem BeforeReturn.releasePath (h : BeforeReturn s auth t xs) (a : ExitData s auth) :
    Path s auth t (releaseEvents t) (released t) ∧ Outcome s (released t) xs := by
  have restored := h.restore a
  refine ⟨?_,h.outcome restored⟩
  exact .wrapper (scalar_observations release_checked h.pos
    (BlsMillerLoop.X86_64.release_grants h.active.live (h.reads a)) restored.live h.active.placed)

theorem BeforeReturn.public (same : Related start other)
    (a : BeforeReturn start auth s xs) (b : BeforeReturn other rights t xs) :
    releaseEvents s = releaseEvents t := by
  have pc : s.rip = t.rip := by rw [a.pos,b.pos,same.pc]
  have sp : s.regs.get .rsp = t.regs.get .rsp := by rw [a.active.top,b.active.top,same.stack]
  exact BlsMillerLoop.X86_64.release_public a.active.live b.active.live pc sp

#print axioms BeforeReturn.outcome
#print axioms BeforeReturn.restore
#print axioms BeforeReturn.releasePath
#print axioms BeforeReturn.public

end Crypto.BlsPairingCheck.X86_64
