import Proofs.KzgTrustedSetupOfBytes.RISCVTest

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Wrapper

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift)
open Crypto.Poly1305.RISCV64 (CodeGrants Op execute observations)
open Crypto.KzgTrustedSetupOfBytes.Image

open Crypto.BlsXmd.RISCV64 (ld li)

def bumpOps (c : Series) : List Op :=
  [ins (.addi 22 22 1) 2,
   match c with | .second => li 5 65 4 | _ => li 5 4096 2,
   ins (.branch .ltu 22 5 (BitVec.ofNat 64 (loopPC c) - BitVec.ofNat 64 (nextPC c - 4)))]

theorem bump_checked (c : Series) :
    checkFragment (bumpPC c) ((bumpOps c).map Crypto.AES128CTR.RISCV64.Op.core) = true := by
  cases c <;> decide +kernel

def bumped (c : Series) (s : CPU) :=
  let n := s.reg 22 + 1#64
  let t := (s.put 22 n).put 5 (BitVec.ofNat 64 c.count)
  let jump := if n.toNat < c.count then loopPC c else nextPC c
  {t with pc := s.pc + (BitVec.ofNat 64 jump - BitVec.ofNat 64 (bumpPC c))}

theorem bump_effect (c : Series) (s : CPU) : execute (bumpOps c) s = bumped c s := by
  cases c <;> simp (config := {decide := true}) [execute,bumpOps,bumped,ins,lift,li,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Crypto.RISCV64.Branch.taken,BitVec.ult,Series.count,loopPC,bumpPC,nextPC,BitVec.add_assoc]
  all_goals split <;> simp [CPU.advance,CPU.put,BitVec.add_assoc]

def bumpLog (c : Series) (s : CPU) : List (List Access) :=
  [[.fetch s.pc 2],[.fetch (s.pc+2) (match c with | .second => 4 | _ => 2)],
    [.fetch (s.pc+(match c with | .second => 6 | _ => 4)) 4]]

theorem bump_events (c : Series) (s : CPU) :
    observations (bumpOps c) s = bumpLog c s := by
  cases c <;> simp (config := {decide := true}) [observations,bumpOps,bumpLog,li,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

theorem bump_linked {base : Addr} (c : Series) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (bumpPC c)) (image : CodeLoadedAt base s)
    (code : CodeGrants riscvInstructions base s) :
    Replay base s (bumpLog c s) (bumped c s) := by
  let ops := (bumpOps c).map Crypto.AES128CTR.RISCV64.Op.core
  have trace : Crypto.AES128CTR.RISCV64.observations ops s = bumpLog c s := by
    rw [← bump_events]
    cases c <;> rfl
  have data : Crypto.AES128CTR.RISCV64.DataGrants ops s := by
    apply data_from_rows
    intro row here a hit
    rw [trace] at here
    unfold bumpLog at here
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl | rfl | rfl <;> simp at hit
  have path := fragment_replay (bump_checked c) pc image code data
  have exec : Crypto.AES128CTR.RISCV64.runDecoded ops s = bumped c s := by
    change Crypto.BlsFp2Sgn0.RISCV64.execute ((bumpOps c).map Crypto.AES128CTR.RISCV64.Op.core) s = _
    rw [Crypto.BlsFp2Sgn0.RISCV64.lift_execute,bump_effect]
  rw [exec,trace] at path
  exact path

#print axioms bump_checked
#print axioms bump_effect
#print axioms bump_events
#print axioms bump_linked

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Wrapper
