import Proofs.BlsFpPow.RISCVStandardFetched
import Proofs.BlsFpPow.RISCVWrapper
import Proofs.RISCV64.SailOpSchedule

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op project)

open Crypto.RISCV64 (Addr CPU Access MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (CodeLoaded DecodedBytes)
open LeanRV64D

abbrev Code (base : Addr) (s : CPU) :=
  CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) base Crypto.BlsFpPow.Standard.riscvInstructions

inductive WrapperSchedule (base : Addr) {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → CPU → List (List Access) → CPU → Prop where
  | nil (tick : Nat) (s : CPU) : WrapperSchedule base env tick s [] s
  | step {tick : Nat} {s out : CPU} {events : List (List Access)} {op : Op} {offset : Nat}
      (site : DecodedBytes decodeChunk Op.width Crypto.BlsFpPow.Standard.riscvInstructions 0 offset op)
      (pc : s.pc = base + BitVec.ofNat 64 offset)
      (code : Code base (s.write (env.advance tick s)))
      (place : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base (env.advance tick s))
      (grants : OperandMemory (s.write (env.advance tick s)) (op.accesses (s.write (env.advance tick s))))
      (tail : WrapperSchedule base env (tick + 1) (op.step (s.write (env.advance tick s))) events out) :
      WrapperSchedule base env tick s (op.accesses (s.write (env.advance tick s)) :: events) out

theorem WrapperSchedule.to_sail {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {events : List (List Access)}
    (path : WrapperSchedule base env tick s events out) {m : Machine}
    (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final, OpSchedule project Op.width Op.step Op.accesses env tick m s events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree m final := by
  induction path generalizing m with
  | nil tick s => exact ⟨m, .nil tick m s, view, fun _ _ => rfl⟩
  | @step tick s out events op offset site pc code place grants tail ih =>
    let live := s.write (env.advance tick s)
    let resumed := resumeRAM m live.mem
    have related : StateAgrees resumed live := resumeRAM_registers m s (env.advance tick s) view.regs
    have platform : SystemRegistersAgree m resumed := fun _ _ => rfl
    obtain ⟨ast, machine, decoded, projected, retired, agrees, stable⟩ :=
      fetched_retires (s := live) (m := resumed) site pc code place grants (board.of_system platform) related
    obtain ⟨final, remaining, sound, preserved⟩ := ih (board.of_system (platform.trans stable)) agrees
    exact ⟨final, .cons decoded projected retired remaining, sound, platform.trans (stable.trans preserved)⟩

end Crypto.BlsFpPow.RISCV64.Standard
