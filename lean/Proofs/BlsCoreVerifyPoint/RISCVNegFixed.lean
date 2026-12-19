import Proofs.BlsCoreVerifyPoint.RISCVNegNative
import Proofs.BlsCoreVerifyPoint.RISCVExit

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}


open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}


section
open Crypto.RISCV64 (Reg)
open Crypto.BlsG1Neg.RISCV64Actual (wrapperPrefix call afterCall prefix_effect complete)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.BlsFpNeg.RISCV64.Standard.Actual (fullCode)

private def serialCode : List Op := wrapperPrefix ++ [Crypto.BlsG1Neg.RISCV64Actual.call] ++ fullCode ++ afterCall

private theorem serialCode_effect (s : CPU) : Crypto.Poly1305.RISCV64.execute serialCode s = complete s := by
  simp only [serialCode, execute_append, prefix_effect]
  rfl

private theorem execute_keeps (ops : List Op) (s : CPU) (r : Reg)
    (safe : ops.all (fun op => op.target != some r) = true) : (Crypto.Poly1305.RISCV64.execute ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    obtain ⟨head, rest⟩ := Bool.and_eq_true_iff.mp safe
    exact (ih (op.step s) rest).trans (op.keeps_register s r (bne_iff_ne.mp head))

theorem NegRun.fixed {e} (h : NegRun base s e t) : BlsXmd.RISCV64.Plain s t := by
  obtain ⟨r,rfl,_,_,_,_,_,rfl⟩ := h
  rw [← serialCode_effect]
  exact ⟨execute_keeps _ _ _ (by decide +kernel),execute_keeps _ _ _ (by decide +kernel)⟩

end

#print axioms NegRun.fixed

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
