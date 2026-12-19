import Proofs.BlsPairingCheck.RISCVDecision
import Proofs.BlsPairingCheck.Copy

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

open Crypto.BlsFp12Conjugate (copyWords)
variable {j : Nat}
open Crypto.RISCV64 (Branch)

def readyCopy : List Op := copyStart
def wordCode : List Op := copyCycle

def copyAt (j : Nat) : Nat := if j = 72 then 292 else 274

structure Index (l : Layout) (j : Nat) (s : Crypto.RISCV64.CPU) : Prop where
  src : s.reg 29 = word l.temp j
  dst : s.reg 30 = word l.work j
  amount : s.reg 7 = BitVec.ofNat 64 (72-j)

set_option maxHeartbeats 11000000 in
theorem copy_checked :
    checkFragment Image.riscvInstructions 264 readyCopy = true ∧ checkFragment Image.riscvInstructions 274 wordCode = true := by
  decide +kernel

theorem setup_copy (p : Pointers l i n k s) :
    let t := runDecoded readyCopy s
    Preserved s t ∧ t.pc = s.pc + 10#64 ∧ memory t = memory s ∧
    Pointers l i n k t ∧ Index l 0 t := by
  dsimp only
  obtain ⟨work,output,remn,cur,num⟩ := p
  simp (config := {decide := true}) [CPU.reg] at work output remn cur num
  refine ⟨⟨?_,?_,?_⟩,?_,?_,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [readyCopy,copyStart,runDecoded,scalar_step,Instruction.step,CPU.advance,CPU.reg,CPU.put,word,
    work,output,remn,cur,num,Layout.temp,BitVec.add_assoc]
  rfl

def startEvents (s : Crypto.RISCV64.CPU) : Trace := nativeEvents (observations readyCopy s)
def copyEvents (s : Crypto.RISCV64.CPU) : Trace := nativeEvents (observations wordCode s)

theorem start_limit (s : Crypto.RISCV64.CPU) : (startEvents s).length ≤ 3 :=
  (by decide : 3 ≤ 3)

theorem copy_limit (s : Crypto.RISCV64.CPU) : (copyEvents s).length ≤ 6 :=
  (by decide : 6 ≤ 6)

theorem start_events (pc : s.pc = t.pc)  :
    startEvents s = startEvents t := by
  cases s
  cases t
  simp only at pc
  subst_vars
  rfl

#print axioms copy_checked
#print axioms setup_copy
#print axioms start_limit
#print axioms copy_limit
#print axioms start_events

end Crypto.BlsPairingCheck.RISCV64
