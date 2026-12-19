import Proofs.BlsMillerLoop.X86Restore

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

variable [FeatureProfile]

open Crypto.X86_64 (savedReg)

structure Outcome (s u : Cpu) (xs : List Pair) : Prop where
  link : u.rip = s.mem.readSize .q (s.regs.get .rsp)
  live : u.ms = none
  stack : u.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, u.regs.get (savedReg i) = s.regs.get (savedReg i)
  holds : Holds (buffers s) (memory u) (evaluate xs)
  acc : Acc (memory u) (buffers s).f (reference xs)
  inputs : Pairs (memory u) (buffers s).pairs xs
  frame : Preserves (buffers s) (BlsMillerLoop.X86_64.stack s) (memory s) (memory u)

def instructionBound (n : Nat) := beforeCost n + 8

theorem BeforeReturn.outcome {u : X86.Cpu} (h : BeforeReturn s auth t xs)
    (r : Restored s t u) : Outcome s u xs := by
  have mem : memory u = memory t := by unfold memory;rw [r.mem]
  obtain ⟨out,inputs⟩ := h.value.result
  refine ⟨r.link,r.live,r.stack,r.saved,?_,?_,?_,?_⟩
  all_goals rw [mem]
  · exact h.value
  · exact out
  · exact inputs
  · exact h.outside

theorem serial {auth' : Authority} (a : Entry s auth) (d : Entry t auth') (same : SamePublic s t)
    (leftIn : AtEntry (buffers s) (memory s) xs)
    (rightIn : AtEntry (buffers t) (memory t) xs) :
    ∃ u w, ∃ es : List Event, es.length ≤ instructionBound (buffers s).count ∧
      Path s auth s es u ∧ Path t auth' t es w ∧ Outcome s u xs ∧ Outcome t w xs := by
  obtain ⟨x,y,front,limit,p,q,ax,ay⟩ := a.paired d same leftIn rightIn
  obtain ⟨r1,c1⟩ := a.releasePath ax
  obtain ⟨r2,c2⟩ := d.releasePath ay
  have pc : x.rip = y.rip := by rw [ax.pos,ay.pos,same.pc]
  have sp : x.regs.get .rsp = y.regs.get .rsp := by rw [ax.active.top,ay.active.top,same.frame]
  have obs : releaseEvents x = releaseEvents y := by
    exact release_public ax.active.live ay.active.live pc sp
  rw [← obs] at r2
  refine ⟨_,_,_,?_,p.append r1,q.append r2,ax.outcome c1,ay.outcome c2⟩
  rw [List.length_append,release_size]
  exact Nat.add_le_add_right limit _

#print axioms BeforeReturn.outcome
#print axioms serial

end Crypto.BlsMillerLoop.X86_64
