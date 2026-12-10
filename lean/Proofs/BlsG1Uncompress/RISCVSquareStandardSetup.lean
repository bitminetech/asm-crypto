import Proofs.BlsG1Uncompress.RISCVParserSetupReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op DataGrants public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (address move)

def squareStandardSetup : List Op := [address 10 2 0, address 11 2 0, address 12 2 144]

theorem square_standard_setup_checked : checkFragment 0x106 squareStandardSetup = true := by decide +kernel

structure SquareStandardSetup (s t : CPU) : Prop where
  left : t.reg 10#5 = s.reg 2#5
  right : t.reg 11#5 = s.reg 2#5
  output : t.reg 12#5 = s.reg 2#5 + 144#64
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 6#64

theorem square_standard_setup_effect (s : CPU) : SquareStandardSetup s (execute squareStandardSetup s) := by
  have zero := Crypto.RISCV64.reg_zero s
  constructor <;> simp (config := {decide := true}) [squareStandardSetup, execute, address, move,
    Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, BitVec.add_assoc, zero]
  all_goals exact Crypto.RISCV64.reg_zero _

theorem square_standard_setup_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x106#64) (pcT : t.pc = base + 0x106#64)
    (same : PublicFlow [0#5, 2#5, 9#5, 18#5, 19#5] s t)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, Replay base s events (execute squareStandardSetup s) ∧
      Replay base t events (execute squareStandardSetup t) ∧
      PublicFlow [0#5, 2#5, 9#5, 10#5, 11#5, 12#5, 18#5, 19#5]
        (execute squareStandardSetup s) (execute squareStandardSetup t) := by
  have ds : DataGrants squareStandardSetup s := DataGrants.no_memory _ _ (by decide +kernel)
  have dt : DataGrants squareStandardSetup t := DataGrants.no_memory _ _ (by decide +kernel)
  have left := fragment_replay square_standard_setup_checked pcS imageS entryS ds
  have right := fragment_replay square_standard_setup_checked pcT imageT entryT dt
  have flow := public_fragment (ops := squareStandardSetup) (selected := [0#5, 2#5, 9#5, 10#5, 11#5, 12#5, 18#5, 19#5])
    (by decide +kernel) same
  rw [← flow.1] at right
  exact ⟨_, left, right, flow.2⟩

end Crypto.BlsG1Uncompress.RISCV64
