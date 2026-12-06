import Proofs.BlsG2Double.RISCVLoops
import Proofs.BlsG2Double.RISCVContext

set_option autoImplicit false
set_option maxRecDepth 15000

namespace Crypto.BlsG2Double.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.AES128CTR.RISCV64 (Op DataGrants run_core observations data_grants_append
  FixedOperands checkFixedOperands DataOperand)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.Poly1305.RISCV64 (execute)

def aesOps (ops : List Crypto.Poly1305.RISCV64.Op) : List Op := ops.map .core

theorem fragment_path {initial s : CPU} {off : Nat} {ops : List Crypto.Poly1305.RISCV64.Op}
    (placed : Placed initial s) (pc : s.pc = initial.pc + BitVec.ofNat 64 off)
    (checked : checkFragment riscvInstructions off (aesOps ops) = true)
    (grants : DataGrants (aesOps ops) s) :
    Path initial s (observations (aesOps ops) s) (execute ops s) := by
  have linked := Path.one placed Image.wrapper checked pc grants
  rw [show Crypto.AES128CTR.RISCV64.runDecoded (aesOps ops) s = execute ops s from run_core _ _] at linked
  exact linked

def loopEvents (ops : List Crypto.Poly1305.RISCV64.Op) (start : CPU) : Nat → List (List Access)
  | 0 => []
  | n+1 => loopEvents ops start n ++ observations (aesOps ops) (loop ops n start)

theorem loop_path {initial start : CPU} {off : Nat} {ops : List Crypto.Poly1305.RISCV64.Op}
    (placed : Placed initial start) (checked : checkFragment riscvInstructions off (aesOps ops) = true)
    (n : Nat)
    (pc : ∀ i < n, (loop ops i start).pc = initial.pc+BitVec.ofNat 64 off)
    (grants : ∀ i < n, DataGrants (aesOps ops) (loop ops i start)) :
    Path initial start (loopEvents ops start n) (loop ops n start) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have earlier := ih (fun i h => pc i (by omega)) (fun i h => grants i (by omega))
    exact earlier.append (fragment_path (earlier.keeps_placed placed) (pc n (by omega)) checked (grants n (by omega)))

theorem test_grants (s : CPU) (allowed : (Access.read (s.reg 29#5) .double).permitted s.mem = true) :
    DataGrants (aesOps testCycle) s := by
  let load : Op := .core (scalar (.load .double 6 29 0#64) 4)
  have head : ((load.accesses s).drop 1).all (Access.permitted s.mem) = true := by
    change (Access.read (s.reg 29#5+0#64) .double).permitted s.mem && true = true
    simpa [BitVec.add_zero] using allowed
  change ((load.accesses s).drop 1).all (Access.permitted s.mem) = true ∧
    DataGrants (aesOps (testCycle.drop 1)) (load.step s)
  exact ⟨head, DataGrants.no_memory _ _ rfl⟩

theorem select_grants (s : CPU) (src : (Access.read (s.reg 29#5) .double).permitted s.mem = true)
    (computed : (Access.read (s.reg 31#5) .double).permitted s.mem = true)
    (dst : (Access.write (s.reg 30#5) .double).permitted s.mem = true) :
    DataGrants (aesOps selectCycle) s := by
  let merge := selectCycle.take 6
  let advance := selectCycle.drop 6
  have split : selectCycle = merge ++ advance := rfl
  have mergeGrants : DataGrants (aesOps merge) s := by
    apply DataGrants.of_fixed_operands _ _ [29#5,30#5,31#5] (FixedOperands.of_check (by decide +kernel))
    intro op present a found
    have address : a ∈ (aesOps merge).filterMap Op.memoryOperand := List.mem_filterMap.mpr ⟨op,present,found⟩
    change a ∈ [⟨false,29#5,0#64,.double⟩, ⟨false,31#5,0#64,.double⟩, ⟨true,30#5,0#64,.double⟩] at address
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at address
    rcases address with rfl | rfl | rfl
    · simpa [DataOperand.access] using src
    · simpa [DataOperand.access] using computed
    · simpa [DataOperand.access] using dst
  rw [split, aesOps, List.map_append]
  exact (data_grants_append _ _ _).mpr ⟨mergeGrants,DataGrants.no_memory _ _ rfl⟩

end Crypto.BlsG2Double.RISCV64
