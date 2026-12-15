import Proofs.Secp256k1LiftX.RISCVCallBound
import Proofs.Secp256k1LiftX.RISCVRootCheck

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay)
open Crypto.Poly1305.RISCV64 (Op DataGrants)
open Crypto.Secp256k1.ModPow.RISCV64 (liftProduct)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)

theorem native_lift_execute (ops : List Op) (s : CPU) :
    Crypto.X25519.Invert.RISCV64.execute (ops.map liftProduct) s = execute ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => exact ih (op.step s)

theorem native_lift_grants (ops : List Op) (s : CPU) (g : DataGrants ops s) :
    Crypto.X25519.Invert.RISCV64.DataGrants (ops.map liftProduct) s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op tail ih => exact ⟨g.1, ih _ g.2⟩

def blockTrace (ops : List Op) (u : CPU) := observations (ops.map liftProduct) u

theorem blockTrace_length (ops : List Op) (s : CPU) : (blockTrace ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    exact congrArg Nat.succ (ih (op.step s))

def checkedBlock (off : Nat) (ops : List Op) : Bool :=
  checkFragment (imagesAt 0) .wrapper off (ops.map liftProduct)

theorem Invocation.block {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {trace off} {ops : List Op}
    (path : Replay (imagesAt base) s trace u)
    (checked : checkedBlock off ops = true)
    (site : u.pc = base + BitVec.ofNat 64 off)
    (grants : DataGrants ops u) :
    Replay (imagesAt base) u (blockTrace ops u) (execute ops u) := by
  have same (k : Nat) (xs : List Crypto.X25519.Invert.RISCV64.Op) :
      checkFragment (imagesAt base) .wrapper k xs = checkFragment (imagesAt 0) .wrapper k xs := by
    induction xs generalizing k with
    | nil => rfl
    | cons a rest ih => simp only [checkFragment,ih]; rfl
  rw [← native_lift_execute]
  exact fragment_replay (images := imagesAt base) (r := .wrapper) (off := off)
    (by rw [same]; exact checked) site (path.keeps_code c.code) (path.keeps_exec c.wrapperExec)
    (native_lift_grants ops u grants)

end Crypto.Secp256k1.LiftX.RISCV64
