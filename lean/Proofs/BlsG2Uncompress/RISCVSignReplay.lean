import Proofs.BlsG2Uncompress.RISCVStatusReplay
import Proofs.BlsG2Uncompress.RISCVSignBranch

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations public_final_fetch)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

theorem sign_data (s : CPU)
    (readable : (Access.read (s.reg 2#5 + 384#64) .double).permitted s.mem = true) :
    DataGrants signDecision s := by
  simpa (config := {decide := true}) [DataGrants, signDecision, insn, scalar, Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.pc_advance] using readable

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem sign_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x1d6#64) (pcT : t.pc = base + 0x1d6#64)
    (same : PublicFlow [0#5, 2#5, 19#5] s t)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (dataS : (Access.read (s.reg 2#5 + 384#64) .double).permitted s.mem = true)
    (dataT : (Access.read (t.reg 2#5 + 384#64) .double).permitted t.mem = true) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events (execute signDecision s) ∧ Replay base t events (execute signDecision t) := by
  have left := fragment_replay sign_checked pcS imageS entryS (sign_data s dataS)
  have right := fragment_replay sign_checked pcT imageT entryT (sign_data t dataT)
  have visible : observations signDecision s = observations signDecision t := by
    change observations ([insn (.load .double 5 2 384) 2, insn (.srli 11 19 5) 4,
      insn (.andi 11 11 1) 2] ++ [insn (.branch .eq 5 11 14) 4]) s = _
    apply public_final_fetch (by decide +kernel) same
    intro u
    rfl
  rw [← visible] at right
  exact ⟨_, (by rw [Crypto.AES128CTR.RISCV64.observations_length]; decide), left, right⟩

theorem sign_destination_agrees (s t : CPU)
    (pc : s.pc = t.pc)
    (header : s.reg 19#5 = t.reg 19#5)
    (sign : s.mem.read64 (s.reg 2#5 + 384#64) = t.mem.read64 (t.reg 2#5 + 384#64)) :
    (execute signDecision s).pc = (execute signDecision t).pc := by
  rw [(route_sign s).pc, (route_sign t).pc, pc, header, sign]

#print axioms sign_data
#print axioms sign_paired
#print axioms sign_destination_agrees

end Crypto.BlsG2Uncompress.RISCV64
