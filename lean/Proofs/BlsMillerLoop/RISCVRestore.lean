import Proofs.BlsMillerLoop.RISCVReload

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loopObservations observations DataGrants)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.RISCV64 (Branch reg_zero)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Addr)
open EthLib.Cryptography.Bls (Fp12)
variable {start : CPU} {s t : Crypto.RISCV64.CPU} {es : Trace} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)

structure Restored (s t u : CPU) : Prop where
  link : u.pc = s.reg 1
  stack : u.reg 2 = s.reg 2
  saved : ∀ i : Fin 13, u.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  platform : u.reg 3 = s.reg 3 ∧ u.reg 4 = s.reg 4
  mem : u.mem = t.mem

theorem BeforeReturn.restore (a : Entry s) (h : BeforeReturn s t xs) :
    Restored s t (released t) := by
  obtain ⟨mem,sp,pc,gp,tp⟩ := release_effect t
  have saved (i : Fin 13) := (reload t i).trans (h.word i)
  refine ⟨?_,?_,saved,⟨gp.trans h.s3,tp.trans h.s4⟩,mem⟩
  · have link : (released t).reg 1 = s.reg 1 := saved 0
    rw [pc,link]
    exact Crypto.HMACSHA256.RISCV64.aligned_link _ a.link
  · rw [sp,h.active.top];exact BitVec.sub_add_cancel _ _

theorem Entry.releasePath (a : Entry s) (h : BeforeReturn s t xs) :
    Path s t (releaseEvents t) (released t) ∧ Restored s t (released t) := by
  have restored := h.restore a
  exact ⟨.wrapper (fragment_observations release_checked h.pos h.active.placed.wrapper (release_grants (a.savedReads h.active))),restored⟩

#print axioms BeforeReturn.restore
#print axioms Entry.releasePath

end Crypto.BlsMillerLoop.RISCV64
