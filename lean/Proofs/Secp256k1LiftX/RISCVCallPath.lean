import Proofs.Secp256k1LiftX.RISCVFieldStep
import Proofs.Secp256k1LiftX.RISCVThroughPower

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay checkFragment fragment_replay)
open Crypto.Secp256k1.ModPow.RISCV64 (liftProduct)
open Crypto.X25519.Invert.RISCV64 (observations DataGrants)

private theorem classify : ∀ i : CallIndex, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  decide +kernel

def setupOps (i : CallIndex) := (callArguments i ++ [callInstruction i]).map liftProduct

private theorem checked (base : Addr) (i : CallIndex) :
    checkFragment (imagesAt base) .wrapper (argumentOffset i) (setupOps i) = true := by
  have same (off : Nat) (ops : List Crypto.X25519.Invert.RISCV64.Op) :
      checkFragment (imagesAt base) .wrapper off ops = checkFragment (imagesAt 0) .wrapper off ops := by
    induction ops generalizing off with
    | nil => rfl
    | cons a rest ih =>
      simp only [checkFragment, ih]
      rfl
  rw [same]
  exact (by decide +kernel : ∀ j : CallIndex,
    checkFragment (imagesAt 0) .wrapper (argumentOffset j) (setupOps j) = true) i

private theorem ready (s : CPU) (i : CallIndex) : DataGrants (setupOps i) s := by
  rcases classify i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩ | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

private theorem executed (s : CPU) (i : CallIndex) :
    Crypto.X25519.Invert.RISCV64.execute (setupOps i) s = entered i s := by
  rcases classify i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

def entryTrace (i : CallIndex) (s : CPU) := observations (setupOps i) s

theorem Invocation.enter_path {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {trace} (i : CallIndex)
    (path : Replay (imagesAt base) s trace u)
    (reg : Registers base s u)
    (site : u.pc = base + BitVec.ofNat 64 (argumentOffset i)) :
    Replay (imagesAt base) u (entryTrace i u) (entered i u) ∧ EnteredCall i base u (entered i u) := by
  refine ⟨?_,enter_call_effect i base u site⟩
  rw [← executed]
  exact fragment_replay (checked base i) site (path.keeps_code c.code) (path.keeps_exec c.wrapperExec) (ready u i)

end Crypto.Secp256k1.LiftX.RISCV64
