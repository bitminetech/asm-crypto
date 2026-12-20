import Proofs.BlsXmd.RISCVProgram
import Proofs.KzgVerifyKzgProof.RISCVPrologue

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Wrapper

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift)
open Crypto.Poly1305.RISCV64 (CodeGrants Op execute observations)
open Crypto.KzgVerifyKzgProof.Image

theorem data_from_rows (s : CPU) (ops : List Crypto.AES128CTR.RISCV64.Op)
    (access : ∀ row ∈ Crypto.AES128CTR.RISCV64.observations ops s, ∀ a ∈ row.drop 1, a.permitted s.mem = true) :
    Crypto.AES128CTR.RISCV64.DataGrants ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op tail ih =>
    exact ⟨List.all_eq_true.mpr (access _ List.mem_cons_self),
      ih _ (fun row h a hit => op.permitted_after s a (access row (List.mem_cons_of_mem _ h) a hit))⟩

def moves : List Op := [mov 9 10,mov 18 11,mov 19 12,mov 20 13,mov 21 14,mov 22 15,mov 23 16]

theorem moves_checked : checkFragment 28 (moves.map Crypto.AES128CTR.RISCV64.Op.core) = true := by
  decide +kernel

def moved (s : CPU) :=
  let t := ((((((s.put 9 (s.reg 10)).put 18 (s.reg 11)).put 19 (s.reg 12)).put 20 (s.reg 13)).put
    21 (s.reg 14)).put 22 (s.reg 15)).put 23 (s.reg 16)
  {t with pc := s.pc+14}

theorem moves_effect (s : CPU) : execute moves s = moved s := by
  simp (config := {decide := true}) [execute,moves,moved,mov,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step]
  simp [show s.reg 0#5 = 0 from rfl,CPU.advance,CPU.put,BitVec.add_assoc]

def moveLog (s : CPU) : List (List Access) :=
  [[.fetch s.pc 2],[.fetch (s.pc+2) 2],[.fetch (s.pc+4) 2],[.fetch (s.pc+6) 2],
   [.fetch (s.pc+8) 2],[.fetch (s.pc+10) 2],[.fetch (s.pc+12) 2]]

theorem moves_events (s : CPU) : observations moves s = moveLog s := by
  simp (config := {decide := true}) [observations,moves,moveLog,mov,ins,lift,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

theorem moves_linked {base : Addr} (s : CPU)
    (pc : s.pc = base + 28#64) (image : CodeLoadedAt base s)
    (code : CodeGrants riscvInstructions base s) :
    Replay base s (moveLog s) (moved s) := by
  have trace : Crypto.AES128CTR.RISCV64.observations (moves.map Crypto.AES128CTR.RISCV64.Op.core) s = moveLog s :=
    moves_events s
  have data : Crypto.AES128CTR.RISCV64.DataGrants (moves.map Crypto.AES128CTR.RISCV64.Op.core) s := by
    apply data_from_rows
    intro row here a hit
    rw [trace] at here
    simp only [moveLog,List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hit
  have path := fragment_replay moves_checked pc image code data
  have exec : Crypto.AES128CTR.RISCV64.runDecoded (moves.map Crypto.AES128CTR.RISCV64.Op.core) s = moved s := by
    change Crypto.BlsFp2Sgn0.RISCV64.execute _ _ = _
    rw [Crypto.BlsFp2Sgn0.RISCV64.lift_execute,moves_effect]
  rw [exec,trace] at path
  exact path

#print axioms data_from_rows
#print axioms moves_checked
#print axioms moves_effect
#print axioms moves_events
#print axioms moves_linked

end Crypto.Kzg.VerifyKzgProof.RISCV64.Wrapper
