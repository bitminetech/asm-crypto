import Proofs.BlsPairingCheck.RISCVReplay
import Proofs.BlsPairingCheck.RISCVCall
import Proofs.AES128CTR.RISCV64Transpose

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Baseline (BorrowScope)

open Crypto.BlsPairingCheck.Image
open Crypto.BlsMillerLoop.RISCV64 (entered)

inductive Site where
  | g2 | g1 | miller | conj | mul | final

def Site.offset : Site → Nat
  | .g2 => 180
  | .g1 => 190
  | .miller => 234
  | .conj => 246
  | .mul => 260
  | .final => 318

def Site.beginAt : Site → Nat
  | .g2 => 160
  | .g1 => 184
  | .miller => 216
  | .conj => 238
  | .mul => 250
  | .final => 308

def Site.argBytes : Site → Nat
  | .g2 => 20
  | .g1 => 6
  | .miller => 18
  | .conj => 8
  | .mul => 10
  | .final => 10

def Site.args : Site → List Op
  | .g2 => g2Args
  | .g1 => g1Args
  | .miller => millerArgs
  | .conj => conjArgs
  | .mul => mulArgs
  | .final => mulArgs

def Site.delta : Site → Int
  | .g2 => riscvG2AffineDelta
  | .g1 => riscvG1AffineDelta
  | .miller => riscvMillerDelta
  | .conj => riscvConjugateDelta
  | .mul => riscvMultiplyDelta
  | .final => riscvFinalDelta

def Site.branch (k : Site) := call k.delta k.offset
def Site.child (k : Site) (base : Word) (s : Crypto.RISCV64.CPU) :=
  entered base k.offset k.delta (runDecoded k.args s)

theorem Site.position (k : Site) : k.beginAt + k.argBytes = k.offset := by
  cases k <;> rfl

theorem Site.pc {s t : Crypto.RISCV64.CPU} {base : Word} (k : Site)
    (start : s.pc = base + BitVec.ofNat 64 k.beginAt)
    (prepared : t.pc = s.pc + BitVec.ofNat 64 k.argBytes) :
    t.pc = base + BitVec.ofNat 64 k.offset := by
  rw [prepared,start,BitVec.add_assoc,← BitVec.ofNat_add,k.position]


def Site.segment (k : Site) := k.args ++ [k.branch]

set_option maxHeartbeats 14000000 in
theorem Site.checked (k : Site) :
    checkFragment riscvInstructions k.beginAt k.segment = true := by
  cases k <;> decide +kernel

theorem Site.grants (k : Site) (s : CPU) : DataGrants k.segment s := by
  cases k <;> repeat' first | exact trivial | exact rfl | constructor

theorem Site.replay {s start : CPU} {sc : BorrowScope} (k : Site)
    (placed : Placed start s) (perm : ScopedPermissions sc s.mem)
    (pc : s.pc = start.pc + BitVec.ofNat 64 k.beginAt)
    (pos : (runDecoded k.args s).pc = s.pc + BitVec.ofNat 64 k.argBytes) :
    Path start sc s (nativeEvents (observations k.segment s)) (k.child start.pc s) := by
  have run := fragment_exact placed perm k.checked pc (k.grants s)
  have h := k.pc pc pos
  have step : runDecoded k.segment s = k.child start.pc s := by
    unfold Site.segment Site.child runDecoded
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact transfer _ _ _ _ h
  rw [step] at run
  exact run

#print axioms Site.position
#print axioms Site.pc
#print axioms Site.checked
#print axioms Site.grants
#print axioms Site.replay

end Crypto.BlsPairingCheck.RISCV64
