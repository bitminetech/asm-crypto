import Proofs.BlsMillerLoop.RISCVBeforeReturn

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

def released (s : Crypto.RISCV64.CPU) := execute release s
def releaseEvents (s : Crypto.RISCV64.CPU) := observations release s

theorem release_checked : checkFragment 354 release = true := by
  decide +kernel

theorem release_size (s : Crypto.RISCV64.CPU) : (releaseEvents s).length = 15 := rfl

theorem BeforeReturn.word (h : BeforeReturn s t xs) (i : Fin 13) :
    t.mem.read64 (t.reg 2 + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register := by
  have valid := Stack.save_valid h.active.fits (by exact (by decide : 0 ≤ 112))
  rw [h.active.top]
  have eq : t.mem.read64 ((stack s).body + BitVec.ofNat 64 (8 * i.val)) =
      (spill s).read64 ((stack s).body + BitVec.ofNat 64 (8 * i.val)) := by
    refine read64_eq_of_cells _ ?_
    intro j
    apply h.saved
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by change 8 * i.val + j.val < 112;omega)
  exact eq.trans (writeWords_word _ _ _ 13 _ i.isLt (by decide))

theorem reload (s : CPU) (i : Fin 13) :
    (released s).reg (frameSlot i.val).register =
      s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (8 * i.val)) := by
  fin_cases i <;>
    simp (config := {decide := true}) [released,release,frameSlot,frameSlots,execute,
      scalar_step,Instruction.step,CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc] <;> rfl

theorem release_effect (s : CPU) :
    let t := released s
    t.mem = s.mem ∧ t.reg 2 = s.reg 2 + 112#64 ∧ t.pc = t.reg 1 &&& ~~~1#64 ∧
    t.reg 3 = s.reg 3 ∧ t.reg 4 = s.reg 4 := by
  simp (config := {decide := true}) [released,release,execute,scalar_step,Instruction.step,
    CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc]

#print axioms release_checked
#print axioms release_size
#print axioms BeforeReturn.word
#print axioms reload
#print axioms release_effect

end Crypto.BlsMillerLoop.RISCV64
