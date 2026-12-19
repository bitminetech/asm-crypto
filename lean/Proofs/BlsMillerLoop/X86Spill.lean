import Proofs.BlsMillerLoop.X86Loop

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

def spill (s : X86.Cpu) := pushedMemory s 6
def pushed (s : X86.Cpu) := execute (callerEnter 8#64 4) s
def install := [move .rbx .rdi,move .rbp .rsi,move .r12 .rdx,move .r13 .rcx]
def installed (s : X86.Cpu) := execute install s
def captured (s : X86.Cpu) := execute capture s

theorem capture_shape (s : X86.Cpu) : captured s = restart (installed (pushed s)) := by simp only [captured,capture,restart,installed,install,pushed,Crypto.Poly1305.X86_64.execute_append]

structure Pushed (s t : X86.Cpu) : Prop where
  top : t.regs.get .rsp = (stack s).body
  mem : t.mem = spill s
  pc : t.rip = s.rip + 14#64
  args : buffers t = buffers s
  live : t.ms = none


theorem push_effect (s : X86.Cpu) (live : s.ms = none) :
    Pushed s (pushed s) := by
  rw [pushed,caller_enter_execution _ _ _ live]
  obtain ⟨ok,pc,regs,mem⟩ := entered_caller_state s 8#64 4
  refine ⟨?_,mem,pc,?_,ok.trans live⟩
  · rw [regs,Regs.get_set_same,callerStack,BitVec.sub_sub];rfl
  · unfold buffers
    rw [regs];simp (config := {decide := true}) [Regs.get_set_ne]

#print axioms capture_shape
#print axioms push_effect

end Crypto.BlsMillerLoop.X86_64
