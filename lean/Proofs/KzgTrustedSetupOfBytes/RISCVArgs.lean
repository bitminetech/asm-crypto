import Proofs.KzgTrustedSetupOfBytes.RISCVBump

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Wrapper

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift)
open Crypto.Poly1305.RISCV64 (CodeGrants Op execute observations)
open Crypto.KzgTrustedSetupOfBytes.Image

open Crypto.BlsXmd.RISCV64 (ld li)
def argsPC : Series → Nat
  | .lagrange => 102
  | .monomial => 152
  | .second => 202


def argsOps (c : Series) : List Op :=
  [li 5 (BitVec.ofNat 64 c.stride) 4,
   .mul false 11 (match c with | .lagrange => 14 | _ => 22) 5,
   ins (.add 11 11 (match c with | .lagrange => 20 | _ => 23)) 2,
   li 5 (BitVec.ofNat 64 c.width) 4,
   .mul false 10 22 5,ins (.add 10 10 21) 2]

theorem args_checked (c : Series) :
    checkFragment (argsPC c) ((argsOps c).map Crypto.AES128CTR.RISCV64.Op.core) = true := by
  cases c <;> decide +kernel

def destination (c : Series) (s : CPU) :=
  (match c with | .lagrange => s.reg 14 | _ => s.reg 22) * BitVec.ofNat 64 c.stride +
    (match c with | .lagrange => s.reg 20 | _ => s.reg 23)

def arguments (c : Series) (s : CPU) :=
  let off := (match c with | .lagrange => s.reg 14 | _ => s.reg 22) * BitVec.ofNat 64 c.stride
  let t := ((s.put 5 (BitVec.ofNat 64 c.stride)).put 11 off).put 11 (destination c s)
  let d := s.reg 22 * BitVec.ofNat 64 c.width
  let u := (t.put 5 (BitVec.ofNat 64 c.width)).put 10 d
  {u.put 10 (d + s.reg 21) with pc := s.pc+20}

theorem args_effect (c : Series) (s : CPU) : execute (argsOps c) s = arguments c s := by
  cases c <;> simp (config := {decide := true}) [execute,argsOps,arguments,destination,Series.stride,
    Series.width,li,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.ofNat_mul,BitVec.ofNat_toNat]
  all_goals simp [CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

def argsLog (s : CPU) : List (List Access) :=
  [[.fetch s.pc 4],[.fetch (s.pc+4) 4],[.fetch (s.pc+8) 2],
   [.fetch (s.pc+10) 4],[.fetch (s.pc+14) 4],[.fetch (s.pc+18) 2]]

theorem args_events (c : Series) (s : CPU) :
    observations (argsOps c) s = argsLog s := by
  cases c <;> simp (config := {decide := true}) [observations,argsOps,argsLog,li,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

theorem args_linked {base : Addr} (c : Series) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (argsPC c)) (image : CodeLoadedAt base s)
    (code : CodeGrants riscvInstructions base s) :
    Replay base s (argsLog s) (arguments c s) := by
  let ops := (argsOps c).map Crypto.AES128CTR.RISCV64.Op.core
  have trace : Crypto.AES128CTR.RISCV64.observations ops s = argsLog s := by
    rw [← args_events]
    cases c <;> rfl
  have data : Crypto.AES128CTR.RISCV64.DataGrants ops s := by
    apply data_from_rows
    intro row here a hit
    rw [trace] at here
    unfold argsLog at here
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hit
  have path := fragment_replay (args_checked c) pc image code data
  have exec : Crypto.AES128CTR.RISCV64.runDecoded ops s = arguments c s := by
    change Crypto.BlsFp2Sgn0.RISCV64.execute ((argsOps c).map Crypto.AES128CTR.RISCV64.Op.core) s = _
    rw [Crypto.BlsFp2Sgn0.RISCV64.lift_execute,args_effect]
  rw [exec,trace] at path
  exact path

#print axioms args_checked
#print axioms args_effect
#print axioms args_events
#print axioms args_linked

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Wrapper
