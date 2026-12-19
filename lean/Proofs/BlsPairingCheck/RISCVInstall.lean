import Proofs.BlsPairingCheck.RISCVSpill

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.RISCV64 (Width)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}
open Crypto.BlsMillerLoop.RISCV64 (spill Restored)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots)
open Crypto.BlsMillerLoop.RISCV64 (Reads)
open Crypto.BlsMillerLoop.RISCV64 (Pushed push_effect pushed)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsMillerLoop.RISCV64 (Writes)

open Crypto.AES128CTR.RISCV64 (observations_append data_grants_append)

def install : List Op := [scalar (.add 9 0 10) 2,scalar (.add 18 0 11) 2,scalar (.add 19 0 12) 2,
  scalar (.load .double 20 9 0) 4,scalar (.addi 21 9 8) 4,scalar (.addi 22 0 0) 2]

def installed (s : Crypto.RISCV64.CPU) := runDecoded install s

theorem capture_checked : checkFragment Image.riscvInstructions 0 capture = true := by
  decide +kernel

theorem install_effect (pairs : s.reg 10 = l.pairs)
    (work : s.reg 11 = l.work) (out : s.reg 12 = l.valid)
    (count : (memory s).read64 l.pairs = BitVec.ofNat 64 l.count) :
    let t := installed s
    Preserved s t ∧ t.pc = s.pc + 16#64 ∧ memory t = memory s ∧
    Pointers l 0 l.count 0 t := by
  dsimp only
  simp (config := {decide := true}) [CPU.reg] at pairs work out
  change s.mem.read64 l.pairs = _ at count
  simp only [installed,install,runDecoded,List.foldl_cons,List.foldl_nil,scalar_step]
  refine ⟨⟨?_,?_,?_⟩,?_,?_,⟨?_,?_,?_,?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [Instruction.step,CPU.put,CPU.advance,CPU.reg,
    BitVec.add_assoc,pairs,work,out,count,Layout.start,Width.load]
  all_goals rfl

#print axioms capture_checked
#print axioms install_effect

end Crypto.BlsPairingCheck.RISCV64
