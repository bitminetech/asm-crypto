import Proofs.BlsMillerLoop.ARMRestore

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (instructionObservation)
open Arm64 (ConditionHolds)
open Crypto.ARM64.Imported (InstructionObservation allPerm_true_iff)
open EthLib.Cryptography.Bls (Fp12)
variable {base : Word} {s t : Arm64.State} {es : List InstructionObservation} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (saveCode frameMem enteredState enter_code savedRegister restoreCode)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)

open Crypto.ARM64.Imported (ModeledCPUABI)

structure Outcome (s u : Arm64.State) (xs : List Pair) : Prop where
  link : u.pc = s.readReg64 .lr
  live : u.status = .Running
  abi : ModeledCPUABI s u
  holds : Holds (buffers s) (memory u) (evaluate xs)
  acc : Acc (memory u) (buffers s).f (reference xs)
  inputs : Pairs (memory u) (buffers s).pairs xs
  frame : Preserves (buffers s) (BlsMillerLoop.ARM64.stack s) (memory s) (memory u)

def instructionBound (n : Nat) := beforeCost n + 7

theorem BeforeReturn.outcome {u : Arm64.State} (h : BeforeReturn base s t xs)
    (r : Restored s t u) : Outcome s u xs := by
  have mem : memory u = memory t := by unfold memory;rw [r.mem]
  obtain ⟨out,inputs⟩ := h.value.result
  refine ⟨r.link,r.live,r.abi,?_,?_,?_,?_⟩
  all_goals rw [mem]
  · exact h.value
  · exact out
  · exact inputs
  · exact h.outside

theorem serial (a : Entry base s) (d : Entry base t) (same : SamePublic s t)
    (leftIn : AtEntry (buffers s) (memory s) xs)
    (rightIn : AtEntry (buffers t) (memory t) xs) :
    ∃ u w, ∃ es : List InstructionObservation, es.length ≤ instructionBound (buffers s).count ∧
      Path base s es u ∧ Path base t es w ∧ Outcome s u xs ∧ Outcome t w xs := by
  obtain ⟨x,y,front,limit,p,q,ax,ay⟩ := a.paired d same leftIn rightIn
  obtain ⟨r1,c1⟩ := a.releasePath ax
  obtain ⟨r2,c2⟩ := d.releasePath ay
  have pc : x.pc = y.pc := by rw [ax.pos,ay.pos]
  have sp : x.sp = y.sp := by rw [ax.active.top,ay.active.top,same.frame]
  have obs : releaseEvents x = releaseEvents y := by
    rw [ax.events a,ay.events d,pc,sp,same.link]
  rw [← obs] at r2
  refine ⟨_,_,_,?_,p.append r1,q.append r2,ax.outcome c1,ay.outcome c2⟩
  rw [List.length_append,release_size]
  exact Nat.add_le_add_right limit _

#print axioms BeforeReturn.outcome
#print axioms serial

end Crypto.BlsMillerLoop.ARM64
