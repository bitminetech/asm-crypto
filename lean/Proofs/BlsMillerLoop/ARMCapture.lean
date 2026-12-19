import Proofs.BlsMillerLoop.ARMSpill

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (instructionObservation)
open Arm64 (ConditionHolds)
open Crypto.ARM64.Imported (InstructionObservation allPerm_true_iff)
open EthLib.Cryptography.Bls (Fp12)
variable {base : Word} {s t : Arm64.State} {es : List InstructionObservation} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (saveCode frameMem enteredState enter_code savedRegister restoreCode)

structure Installed (s t : Arm64.State) : Prop where
  top : t.sp = s.sp
  mem : t.mem = s.mem
  pc : t.pc = s.pc + 16#64
  args : Arguments (buffers s) t
  live : t.status = s.status
  x18 : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  vregs : t.vregs = s.vregs
  fpsr : t.fpsr = s.fpsr
  tpidrEl0 : t.tpidrEl0 = s.tpidrEl0

theorem install_effect (s : Arm64.State) :
    Installed s (installed s) := by
  constructor
  all_goals first | refine Arguments.mk ⟨?_,?_⟩ ?_ ?_ | skip
  all_goals simp (config := {decide := true}) [installed,install,buffers,move,runDecoded,
    Arm64.execInstWithSvc,Arm64.State.readReg,Arm64.State.readReg64,Arm64.State.writeReg,
    Arm64.State.writeReg64,Arm64.State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,
    Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,BitVec.add_assoc]

structure Captured (s t : Arm64.State) : Prop where
  top : t.sp = (stack s).body
  pc : t.pc = s.pc + 52#64
  args : Arguments (buffers s) t
  row : OnRow (buffers s) 0 t
  mem : t.mem = spill s
  live : t.status = s.status
  x18 : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  vregs : t.vregs = s.vregs
  fpsr : t.fpsr = s.fpsr
  tpidrEl0 : t.tpidrEl0 = s.tpidrEl0

theorem capture_effect (s : Arm64.State) (aligned : s.spAligned = true)
    (frame : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Captured s (captured s) := by
  have p := push_effect s aligned frame write
  have q := install_effect (pushed s)
  have args : Arguments (buffers s) (installed (pushed s)) := p.args ▸ q.args
  have z := restart_effect args
  rw [capture_shape]
  refine ⟨z.stack.trans (q.top.trans p.top),?_,args.keep z.regs.fixed,z.row,?_,z.live.trans (q.live.trans p.live),z.regs.x18.trans (q.x18.trans p.x18),z.regs.vregs.trans (q.vregs.trans p.vregs),z.regs.fpsr.trans (q.fpsr.trans p.fpsr),z.regs.tpidrEl0.trans (q.tpidrEl0.trans p.tpidrEl0)⟩
  · rw [z.pc,q.pc,p.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  · rw [z.mem,q.mem,p.mem]

#print axioms install_effect
#print axioms capture_effect

end Crypto.BlsMillerLoop.ARM64
