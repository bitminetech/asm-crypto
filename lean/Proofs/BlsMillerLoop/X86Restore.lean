import Proofs.BlsMillerLoop.X86Reload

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
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (read8_of_cell)

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsFp6Mul.X86_64 (restrict)
variable {start : Cpu} {auth : Authority} {s t : X86.Cpu} {es : List Event} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.Poly1305.X86_64 (saveWord)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.X86_64 (byteView_write64)
open Crypto.Poly1305.X86_64 (callerEnter callerStack enteredCaller caller_enter_execution entered_caller_state)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)

open Crypto.X86_64 (savedReg)

structure Restored (s t u : Cpu) : Prop where
  link : u.rip = s.mem.readSize .q (s.regs.get .rsp)
  live : u.ms = none
  stack : u.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, u.regs.get (savedReg i) = s.regs.get (savedReg i)
  mem : u.mem = t.mem

variable [FeatureProfile]

theorem BeforeReturn.restore (a : Entry s auth) (h : BeforeReturn s auth t xs) :
    Restored s t (released t) := by
  have z := BlsClearCofactor.X86_64.restore_effect s t (h.ready a)
  exact ⟨z.pc,z.live,z.stack,z.saved,z.memory⟩

theorem Entry.releasePath (a : Entry s auth) (h : BeforeReturn s auth t xs) :
    Path s auth t (releaseEvents t) (released t) ∧ Restored s t (released t) := by
  have restored := h.restore a
  exact ⟨.wrapper (scalar_observations release_checked h.pos (release_grants h.active.live (h.reads a)) restored.live h.active.placed),restored⟩

#print axioms BeforeReturn.restore
#print axioms Entry.releasePath

end Crypto.BlsMillerLoop.X86_64
