import Proofs.BlsMillerLoop.RISCVLoop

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

def spill (s : Crypto.RISCV64.CPU) := writeWords s.mem ((stack s).body) (fun i => s.reg (frameSlot i).register) 13
def pushed (s : Crypto.RISCV64.CPU) := execute enter s
def install := [scalar (.add 9 0 10) 2,scalar (.add 18 0 11) 2,scalar (.add 19 0 12) 2,scalar (.add 20 0 13) 2]
def installed (s : Crypto.RISCV64.CPU) := execute install s
def captured (s : Crypto.RISCV64.CPU) := execute capture s

theorem capture_shape (s : Crypto.RISCV64.CPU) : captured s = restart (installed (pushed s)) := by simp only [captured,capture,restart,installed,install,pushed,Crypto.BlsFp12CyclotomicPow.RISCV64.execute_append]

structure Pushed (s t : Crypto.RISCV64.CPU) : Prop where
  top : t.reg 2 = (stack s).body
  mem : t.mem = spill s
  pc : t.pc = s.pc + 28#64
  args : buffers t = buffers s

  s3 : t.reg 3 = s.reg 3
  s4 : t.reg 4 = s.reg 4

theorem push_effect (s : Crypto.RISCV64.CPU) :
    Pushed s (pushed s) := by
  simp only [pushed,enter,execute,List.foldl_cons,List.foldl_nil,scalar_step]
  constructor
  all_goals simp (config := {decide := true}) [Instruction.step,
    CPU.put,CPU.advance,CPU.write,CPU.reg,BitVec.add_assoc,stack,Stack.body,
    spill,buffers,writeWords,frameSlot,frameSlots,BitVec.sub_eq_add_neg]
  all_goals rfl

#print axioms capture_shape
#print axioms push_effect

end Crypto.BlsMillerLoop.RISCV64
