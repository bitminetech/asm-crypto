import Proofs.BlsMillerLoop.RISCVSpill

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

structure Installed (s t : Crypto.RISCV64.CPU) : Prop where
  top : t.reg 2 = s.reg 2
  mem : t.mem = s.mem
  pc : t.pc = s.pc + 8#64
  args : Arguments (buffers s) t

  s3 : t.reg 3 = s.reg 3
  s4 : t.reg 4 = s.reg 4

theorem install_effect (s : Crypto.RISCV64.CPU) :
    Installed s (installed s) := by
  constructor
  all_goals first | refine Arguments.mk ⟨?_,?_⟩ ?_ ?_ | skip
  all_goals simp (config := {decide := true}) [installed,install,buffers,execute,scalar_step,
    Instruction.step,CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc]

structure Captured (s t : Crypto.RISCV64.CPU) : Prop where
  top : t.reg 2 = (stack s).body
  pc : t.pc = s.pc + 40#64
  args : Arguments (buffers s) t
  row : OnRow (buffers s) 0 t
  mem : t.mem = spill s

  s3 : t.reg 3 = s.reg 3
  s4 : t.reg 4 = s.reg 4

theorem capture_effect (s : Crypto.RISCV64.CPU) :
    Captured s (captured s) := by
  have p := push_effect s
  have q := install_effect (pushed s)
  have args : Arguments (buffers s) (installed (pushed s)) := p.args ▸ q.args
  have z := restart_effect args
  rw [capture_shape]
  refine ⟨z.stack.trans (q.top.trans p.top),?_,args.keep z.regs.fixed,z.row,?_,z.regs.s3.trans (q.s3.trans p.s3),z.regs.s4.trans (q.s4.trans p.s4)⟩
  · rw [z.pc,q.pc,p.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  · rw [z.mem,q.mem,p.mem]

#print axioms install_effect
#print axioms capture_effect

end Crypto.BlsMillerLoop.RISCV64
