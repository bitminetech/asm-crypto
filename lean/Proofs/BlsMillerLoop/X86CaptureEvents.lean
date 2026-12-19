import Proofs.BlsMillerLoop.X86StackGrants

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord observations Grants)
open Crypto.Baseline (Authority)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (read8_of_cell)

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsFp6Mul.X86_64 (restrict)
variable {start : Cpu} {auth : Authority} {s t : X86.Cpu} {es : List Event} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.Poly1305.X86_64 (saveWord)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.X86_64 (byteView_write64)
open Crypto.Poly1305.X86_64 (callerEnter callerStack enteredCaller caller_enter_execution entered_caller_state)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)

def captureEvents (s : X86.Cpu) := observations capture s

theorem capture_checked : scalarCheck 0 capture = true := by
  decide +kernel

theorem capture_size (s : X86.Cpu) : (captureEvents s).length = 13 := rfl

open Crypto.BlsFp12CyclotomicPow.X86_64 (observations_append)
open Crypto.Poly1305.X86_64 (execute_append)

theorem install_public (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    observations install s = observations install t := by
  have moved (u : Cpu) (d a : GPR) (ok : u.ms = none) :
      X86.step (move d a) u = {u with regs := u.regs.set d (u.regs.get a), rip := u.rip + 3#64} :=
    Crypto.BlsFp2Neg.X86_64.move_effect u d a ok
  simp only [install,observations,moved,ls,lt]
  simp [move,observed,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,pc]

variable [FeatureProfile]
local instance : BlsFp12CyclotomicPow.X86_64.FeatureProfile := ⟨BlsG2Double.X86_64.hasADX⟩

theorem capture_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) : captureEvents s = captureEvents t := by
  have p := push_effect s ls
  have q := push_effect t lt
  have same : (pushed s).rip = (pushed t).rip := by rw [p.pc,q.pc,pc]
  have sp' : (pushed s).regs.get .rsp = (pushed t).regs.get .rsp := by
    rw [p.top,q.top];simp [Stack.body,stack,sp]
  have u := install_effect (pushed s) p.live
  have v := install_effect (pushed t) q.live
  have tail := restart_public (by rw [u.pc,v.pc,same] : (installed (pushed s)).rip = (installed (pushed t)).rip)
    (by rw [u.top,v.top,sp']) u.live v.live
  change observations (callerEnter 8#64 4 ++ install ++ beginPass) s =
    observations (callerEnter 8#64 4 ++ install ++ beginPass) t
  simp only [observations_append,execute_append]
  exact congrArg₂ List.append (congrArg₂ List.append (push_public ls lt pc sp)
    (install_public same p.live q.live)) tail

#print axioms capture_checked
#print axioms capture_size
#print axioms install_public
#print axioms capture_public

end Crypto.BlsMillerLoop.X86_64
