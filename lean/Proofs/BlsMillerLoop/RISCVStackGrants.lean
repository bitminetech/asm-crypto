import Proofs.BlsMillerLoop.RISCVLocalWrite
import Proofs.BlsFp12CyclotomicPow.RISCVEntryReplay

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

open Crypto.BlsFp12CyclotomicPow.RISCV64 (frame_grants shape data_append)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked)

def saveWords : List Crypto.Poly1305.RISCV64.Op := [
  Crypto.Poly1305.RISCV64.scalar (.store .double 1 2 0) 2,
  Crypto.Poly1305.RISCV64.scalar (.store .double 8 2 8) 2,
  Crypto.Poly1305.RISCV64.scalar (.store .double 9 2 16) 2,
  Crypto.Poly1305.RISCV64.scalar (.store .double 18 2 24) 2,
  Crypto.Poly1305.RISCV64.scalar (.store .double 19 2 32) 2,
  Crypto.Poly1305.RISCV64.scalar (.store .double 20 2 40) 2,
  Crypto.Poly1305.RISCV64.scalar (.store .double 21 2 48) 2,
  Crypto.Poly1305.RISCV64.scalar (.store .double 22 2 56) 2,
  Crypto.Poly1305.RISCV64.scalar (.store .double 23 2 64) 2,
  Crypto.Poly1305.RISCV64.scalar (.store .double 24 2 72) 2,
  Crypto.Poly1305.RISCV64.scalar (.store .double 25 2 80) 2,
  Crypto.Poly1305.RISCV64.scalar (.store .double 26 2 88) 2,
  Crypto.Poly1305.RISCV64.scalar (.store .double 27 2 96) 2]

def loadWords : List Crypto.Poly1305.RISCV64.Op := [
  Crypto.Poly1305.RISCV64.scalar (.load .double 1 2 0) 2,
  Crypto.Poly1305.RISCV64.scalar (.load .double 8 2 8) 2,
  Crypto.Poly1305.RISCV64.scalar (.load .double 9 2 16) 2,
  Crypto.Poly1305.RISCV64.scalar (.load .double 18 2 24) 2,
  Crypto.Poly1305.RISCV64.scalar (.load .double 19 2 32) 2,
  Crypto.Poly1305.RISCV64.scalar (.load .double 20 2 40) 2,
  Crypto.Poly1305.RISCV64.scalar (.load .double 21 2 48) 2,
  Crypto.Poly1305.RISCV64.scalar (.load .double 22 2 56) 2,
  Crypto.Poly1305.RISCV64.scalar (.load .double 23 2 64) 2,
  Crypto.Poly1305.RISCV64.scalar (.load .double 24 2 72) 2,
  Crypto.Poly1305.RISCV64.scalar (.load .double 25 2 80) 2,
  Crypto.Poly1305.RISCV64.scalar (.load .double 26 2 88) 2,
  Crypto.Poly1305.RISCV64.scalar (.load .double 27 2 96) 2]

def adjust : Op := scalar (.addi 2 2 (-112#64)) 2
def unwind : List Op := [scalar (.addi 2 2 112) 2,scalar .ret 2]

theorem save_partition : enter = adjust :: saveWords.map Op.core := by decide +kernel
theorem restore_partition : release = loadWords.map Op.core ++ unwind := by decide +kernel

theorem grant_checks : sizedPhaseChecked 112 [] [2] (shape saveWords) = true ∧
    sizedPhaseChecked 112 [2] [] (shape loadWords) = true := by decide +kernel

def Writes (s : CPU) := ∀ n : Nat, n % 8 = 0 → n + 8 ≤ 112 →
  (Crypto.RISCV64.Access.write ((stack s).body + BitVec.ofNat 64 n) .double).permitted s.mem = true

def Reads (s : CPU) := ∀ n : Nat, n % 8 = 0 → n + 8 ≤ 112 →
  (Crypto.RISCV64.Access.read (s.reg 2 + BitVec.ofNat 64 n) .double).permitted s.mem = true

theorem capture_grants (write : Writes s) : DataGrants capture s := by
  have first : (adjust.step s).reg 2#5 = (stack s).body := by
    simp [adjust,scalar_step,Instruction.step,stack,Stack.body,CPU.advance,CPU.put,CPU.reg,BitVec.sub_eq_add_neg]
  have access : SizedWindows 112 [] [2] (adjust.step s) := by
    refine ⟨by simp,?_⟩
    intro r mem n align fit
    obtain rfl : r = 2#5 := by simpa using mem
    rw [first]
    exact write n align fit
  rw [capture,data_append,data_append,save_partition]
  exact ⟨⟨⟨rfl,frame_grants access grant_checks.1⟩,rfl,rfl,rfl,rfl,trivial⟩,rfl,rfl,trivial⟩

theorem release_grants (read : Reads s) : DataGrants release s := by
  have access : SizedWindows 112 [2] [] s := by
    refine ⟨?_,by simp⟩
    intro r mem n align fit
    obtain rfl : r = 2#5 := by simpa using mem
    exact read n align fit
  rw [restore_partition,data_append]
  exact ⟨frame_grants access grant_checks.2,rfl,rfl,trivial⟩

#print axioms save_partition
#print axioms restore_partition
#print axioms grant_checks
#print axioms capture_grants
#print axioms release_grants

end Crypto.BlsMillerLoop.RISCV64
