import Proofs.KzgVerifyBlobKzgProof.RISCVTest

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Wrapper

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift)
open Crypto.Poly1305.RISCV64 (CodeGrants Op execute observations)
open Crypto.KzgVerifyBlobKzgProof.Image

open Crypto.BlsXmd.RISCV64 (ld li)

open Crypto.BlsXmd.RISCV64 (add)

def argsOps : Phase → List Op
  | .commitment => [add 23 21 8,lift (.lui 5 131072),ins (.add 24 23 5),mov 10 19,mov 11 24]
  | .parse => [mov 12 23,mov 10 18,ins (.auipc 11 4096),add 11 11 1226]
  | .proof => [mov 10 20,add 11 24 144]
  | .verify => [lift (.lui 5 1179648),add 5 5 288,ins (.add 10 9 5),mov 11 24,mov 12 22]

def arguments (c : Phase) (s : CPU) : CPU := match c with
  | .commitment =>
      {((((s.put 23 (s.reg 21 + 8)).put 5 131072).put 24 (s.reg 21 + 131080)).put
        10 (s.reg 19)).put 11 (s.reg 21 + 131080) with pc := s.pc+16}
  | .parse =>
      {(((s.put 12 (s.reg 23)).put 10 (s.reg 18)).put 11 (s.pc + 4100)).put 11 (s.pc + 5326) with pc := s.pc+12}
  | .proof =>
      {(s.put 10 (s.reg 20)).put 11 (s.reg 24 + 144) with pc := s.pc+6}
  | .verify =>
      {((((s.put 5 1179648).put 5 1179936).put 10 (s.reg 9 + 1179936)).put 11 (s.reg 24)).put 12 (s.reg 22) with pc := s.pc+16}

theorem args_effect (c : Phase) (s : CPU) : execute (argsOps c) s = arguments c s := by
  cases c <;> simp (config := {decide := true}) [execute,argsOps,arguments,add,mov,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,show s.reg 0#5 = 0 from rfl]
  all_goals simp [CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

def argsLog (c : Phase) (s : CPU) : List (List Access) := match c with
  | .commitment => [[.fetch s.pc 4],[.fetch (s.pc+4) 4],[.fetch (s.pc+8) 4],[.fetch (s.pc+12) 2],[.fetch (s.pc+14) 2]]
  | .parse => [[.fetch s.pc 2],[.fetch (s.pc+2) 2],[.fetch (s.pc+4) 4],[.fetch (s.pc+8) 4]]
  | .proof => [[.fetch s.pc 2],[.fetch (s.pc+2) 4]]
  | .verify => [[.fetch s.pc 4],[.fetch (s.pc+4) 4],[.fetch (s.pc+8) 4],[.fetch (s.pc+12) 2],[.fetch (s.pc+14) 2]]

theorem args_events (c : Phase) (s : CPU) :
    observations (argsOps c) s = argsLog c s := by
  cases c <;> simp (config := {decide := true}) [observations,argsOps,argsLog,add,mov,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]


theorem args_checked (c : Phase) :
    checkFragment (argPC c) ((argsOps c).map Crypto.AES128CTR.RISCV64.Op.core) = true := by
  cases c <;> decide +kernel

theorem args_linked {base : Addr} (c : Phase) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (argPC c)) (image : CodeLoadedAt base s)
    (code : CodeGrants riscvInstructions base s) :
    Replay base s (argsLog c s) (arguments c s) := by
  let ops := (argsOps c).map Crypto.AES128CTR.RISCV64.Op.core
  have trace : Crypto.AES128CTR.RISCV64.observations ops s = argsLog c s := by
    rw [← args_events c]
    cases c <;> rfl
  have data : Crypto.AES128CTR.RISCV64.DataGrants ops s := by
    apply Crypto.AES128CTR.RISCV64.DataGrants.no_memory
    cases c <;> decide +kernel
  have path := fragment_replay (args_checked c) pc image code data
  have exec : Crypto.AES128CTR.RISCV64.runDecoded ops s = arguments c s := by
    change Crypto.BlsFp2Sgn0.RISCV64.execute ((argsOps c).map Crypto.AES128CTR.RISCV64.Op.core) s = _
    rw [Crypto.BlsFp2Sgn0.RISCV64.lift_execute,args_effect]
  rw [exec,trace] at path
  exact path

#print axioms args_effect
#print axioms args_events
#print axioms args_checked
#print axioms args_linked

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Wrapper
