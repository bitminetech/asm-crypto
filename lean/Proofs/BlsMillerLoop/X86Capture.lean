import Proofs.BlsMillerLoop.X86Spill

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

structure Installed (s t : X86.Cpu) : Prop where
  top : t.regs.get .rsp = s.regs.get .rsp
  mem : t.mem = s.mem
  pc : t.rip = s.rip + 12#64
  args : Arguments (buffers s) t
  live : t.ms = none


theorem install_effect (s : X86.Cpu) (live : s.ms = none) :
    Installed s (installed s) := by
  have moved (t : Cpu) (d a : GPR) (ok : t.ms = none) :
      X86.step (move d a) t = {t with regs := t.regs.set d (t.regs.get a), rip := t.rip + 3#64} :=
    Crypto.BlsFp2Neg.X86_64.move_effect t d a ok
  refine ⟨?_,?_,?_,⟨⟨?_,?_⟩,?_,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [installed,install,buffers,execute,moved,live,
    Regs.get_set_ne,BitVec.add_assoc]

structure Captured (s t : X86.Cpu) : Prop where
  top : t.regs.get .rsp = (stack s).body
  pc : t.rip = s.rip + 33#64
  args : Arguments (buffers s) t
  row : OnRow (buffers s) 0 t
  mem : t.mem = (spill s).writeSize .q (stack s).body (s.regs.get .rdx)
  live : t.ms = none


theorem capture_effect (s : X86.Cpu) (live : s.ms = none) :
    Captured s (captured s) := by
  have p := push_effect s live
  have q := install_effect (pushed s) p.live
  have args : Arguments (buffers s) (installed (pushed s)) := p.args ▸ q.args
  have z := restart_effect args q.live
  rw [capture_shape]
  refine ⟨z.stack.trans (q.top.trans p.top),?_,args.keep z.regs.fixed,z.row,?_,z.live⟩
  · rw [z.pc,q.pc,p.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  · rw [z.mem,q.mem,p.mem,q.top,p.top,args.size]
    simp [buffers]

#print axioms install_effect
#print axioms capture_effect

end Crypto.BlsMillerLoop.X86_64
