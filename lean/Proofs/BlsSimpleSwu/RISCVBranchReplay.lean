import Proofs.BlsSimpleSwu.RISCVSignBranch
import Proofs.BlsSimpleSwu.RISCVStatusBranch
import Proofs.BlsSimpleSwu.RISCVFrameReplay

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3300000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations public_final_fetch)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def SignReads (s : CPU) : Prop :=
  (Access.read (s.reg 2#5 + 864#64) .double).permitted s.mem = true ∧
  (Access.read (s.reg 2#5 + 872#64) .double).permitted s.mem = true

theorem sign_data (s : CPU)
    (readable : SignReads s) :
    DataGrants signTest s := by
  rw [sign_decision_code]
  simpa (config := {decide := true}) [DataGrants, SignReads, insn, scalar, Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.pc_advance] using readable

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem sign_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 348#64) (pcT : t.pc = base + 348#64)
    (same : PublicFlow [0#5, 2#5] s t)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (dataS : SignReads s)
    (dataT : SignReads t) :
    ∃ events, events.length = 3 ∧ Replay base s events (execute signTest s) ∧ Replay base t events (execute signTest t) := by
  have left := fragment_replay signTest_checked pcS imageS entryS (sign_data s dataS)
  have right := fragment_replay signTest_checked pcT imageT entryT (sign_data t dataT)
  have visible : observations signTest s = observations signTest t := by
    rw [sign_decision_code]
    change observations ([insn (.load .double 5 2 864) 4, insn (.load .double 6 2 872) 4] ++
      [insn (.branch .eq 5 6 14) 4]) s = _
    apply public_final_fetch (by decide +kernel) same
    intro u
    rfl
  rw [← visible] at right
  exact ⟨_, (by rw [Crypto.AES128CTR.RISCV64.observations_length]; decide), left, right⟩


def statusOffset (second : Bool) : Nat := if second then 306 else 278

theorem status_checked (second : Bool) : checkFragment (statusOffset second) (rootCheck second) = true := by
  cases second
  · exact firstTest_checked
  · exact secondTest_checked

theorem status_replay {base : Addr} (second : Bool) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (statusOffset second))
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s) :
    Replay base s [[Access.fetch (base + BitVec.ofNat 64 (statusOffset second)) 2]]
      (execute (rootCheck second) s) := by
  have path := fragment_replay (status_checked second) pc image entry (root_data _ _)
  have trace : observations (rootCheck second) s = [[Access.fetch s.pc 2]] := by
    rw [root_shape]; rfl
  rw [trace, pc] at path
  exact path

theorem jump_effect (s : CPU) : execute jump s = s.advance 68 := by
  rw [jump_decode]; rfl

theorem jump_replay {base : Addr} (s : CPU) (pc : s.pc = base + 166#64)
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s) :
    Replay base s [[Access.fetch (base + 166#64) 2]] (s.advance 68) := by
  have path := fragment_replay jump_checked pc image entry (DataGrants.no_memory _ _ (by decide +kernel))
  have trace : observations jump s = [[Access.fetch s.pc 2]] := by rw [jump_decode]; rfl
  rw [trace, pc] at path
  rw [← jump_effect]; exact path

#print axioms sign_data
#print axioms sign_paired
#print axioms status_checked
#print axioms status_replay
#print axioms jump_effect
#print axioms jump_replay

end Crypto.BlsSimpleSwu.RISCV64
