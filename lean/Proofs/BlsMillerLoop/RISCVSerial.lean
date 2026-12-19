import Proofs.BlsMillerLoop.RISCVRestore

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

theorem release_public (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    releaseEvents s = releaseEvents t := by
  have top : s.regs[2] = t.regs[2] := sp
  simp (config := {decide := true}) [releaseEvents,release,observations,Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.put,CPU.advance,CPU.reg,pc,top]

structure Outcome (s u : CPU) (xs : List Pair) : Prop where
  link : u.pc = s.reg 1
  stack : u.reg 2 = s.reg 2
  saved : ∀ i : Fin 13, u.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  platform : u.reg 3 = s.reg 3 ∧ u.reg 4 = s.reg 4
  holds : Holds (buffers s) (memory u) (evaluate xs)
  acc : Acc (memory u) (buffers s).f (reference xs)
  inputs : Pairs (memory u) (buffers s).pairs xs
  frame : Preserves (buffers s) (BlsMillerLoop.RISCV64.stack s) (memory s) (memory u)

def instructionBound (n : Nat) := beforeCost n + 15

theorem BeforeReturn.outcome {u : Crypto.RISCV64.CPU} (h : BeforeReturn s t xs)
    (r : Restored s t u) : Outcome s u xs := by
  have mem : memory u = memory t := by unfold memory;rw [r.mem]
  obtain ⟨out,inputs⟩ := h.value.result
  refine ⟨r.link,r.stack,r.saved,r.platform,?_,?_,?_,?_⟩
  all_goals rw [mem]
  · exact h.value
  · exact out
  · exact inputs
  · exact h.outside

theorem serial (a : Entry s) (d : Entry t) (same : SamePublic s t)
    (leftIn : AtEntry (buffers s) (memory s) xs)
    (rightIn : AtEntry (buffers t) (memory t) xs) :
    ∃ u w, ∃ es : Trace, es.length ≤ instructionBound (buffers s).count ∧
      Path s s es u ∧ Path t t es w ∧ Outcome s u xs ∧ Outcome t w xs := by
  obtain ⟨x,y,front,limit,p,q,ax,ay⟩ := a.paired d same leftIn rightIn
  obtain ⟨r1,c1⟩ := a.releasePath ax
  obtain ⟨r2,c2⟩ := d.releasePath ay
  have pc : x.pc = y.pc := by rw [ax.pos,ay.pos,same.pc]
  have sp : x.reg 2 = y.reg 2 := by rw [ax.active.top,ay.active.top,same.frame]
  have obs : releaseEvents x = releaseEvents y := by
    exact release_public pc sp
  rw [← obs] at r2
  refine ⟨_,_,_,?_,p.append r1,q.append r2,ax.outcome c1,ay.outcome c2⟩
  rw [List.length_append,release_size]
  exact Nat.add_le_add_right limit _

#print axioms release_public
#print axioms BeforeReturn.outcome
#print axioms serial

end Crypto.BlsMillerLoop.RISCV64
