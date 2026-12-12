import Proofs.BlsKeyValidate.RISCVLaunch
import Reference.BlsKeyValidate

set_option maxRecDepth 20000
set_option maxHeartbeats 4200000

namespace Crypto.BlsKeyValidate.RISCV64

open Crypto.RISCV64 (CPU Addr Access reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.BlsFp6Mul.RISCV64 (move)
open Crypto.Poly1305.RISCV64 (callerLeave frameSlotAddress PublicFlow)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations DataGrants public_final_fetch)
open Crypto.HMACSHA256.RISCV64 (frameSlots FrameSlot)
open Crypto.BlsFp2Sgn0.RISCV64 (lift_execute)

def published (s : CPU) : CPU := runDecoded publish s
def flagWord (s : CPU) : BitVec 64 := if s.reg 10#5 = 0 then 1 else 0

structure Published (s : CPU) : Prop where
  stack : (published s).reg 2#5 = s.reg 2#5
  memory : (published s).mem = s.mem.write64 (s.reg 18#5) (flagWord s)
  status : (published s).reg 10#5 = 0#64

theorem publish_effect (s : CPU) : Published s := by
  constructor <;> simp (config := {decide := true}) [published, publish, runDecoded, move, zero,
    Op.step, flagWord, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    reg_put, reg_advance, reg_zero, Crypto.RISCV64.Width.store]
  rw [show s.reg 0#5 = 0#64 from rfl, BitVec.zero_add]

theorem publish_grants (s : CPU)
    (write : (Access.write (s.reg 18#5) .double).permitted s.mem = true) :
    DataGrants publish s := by
  simpa (config := {decide := true}) [publish, move, zero, DataGrants, Op.accesses, flagWord,
    Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    reg_put, reg_advance] using write

theorem finish_grants (s : CPU)
    (write : (Access.write (s.reg 18#5) .double).permitted s.mem = true)
    (restore : ∀ slot ∈ frameSlots, (Access.read (frameSlotAddress 144 (published s) slot) .double).permitted (published s).mem = true) :
    DataGrants finish s := by
  rw [finish, Crypto.AES128CTR.RISCV64.data_grants_append]
  exact ⟨publish_grants s write, Crypto.AES128CTR.RISCV64.caller_leave_data _ 144 restore⟩

theorem finish_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5)
    (out : s.reg 18#5 = t.reg 18#5) :
    observations finish s = observations finish t := by
  let front := finish.take 18
  let last : Op := BlsG1Uncompress.RISCV64.insn .ret 2
  have parts : finish = front ++ [last] := by decide +kernel
  rw [parts]
  apply public_final_fetch (known := [2#5, 18#5])
  · decide +kernel
  · refine ⟨pc, ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact sp
    · exact out
  · intro u
    rfl

theorem finish_effect (s : CPU) :
    let t := runDecoded finish s
    t.reg 10#5 = 0#64 ∧ t.reg 2#5 = s.reg 2#5 + 256#64 ∧
      t.pc = (published s).mem.read64 (s.reg 2#5 + 144#64) &&& ~~~(1#64) ∧
      t.mem = (published s).mem ∧
      (∀ slot ∈ frameSlots, t.reg slot.register =
        (published s).mem.read64 (frameSlotAddress 144 s slot)) ∧
      t.reg 3#5 = s.reg 3#5 ∧ t.reg 4#5 = s.reg 4#5 := by
  let u := published s
  have pub := publish_effect s
  have run : runDecoded finish s = Crypto.Poly1305.RISCV64.execute (callerLeave 144) u := by
    unfold finish
    rw [Crypto.AES128CTR.RISCV64.run_append]
    exact lift_execute _ _
  change (runDecoded finish s).reg 10#5 = _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [run, ← lift_execute]
    change (runDecoded ((callerLeave 144).map Op.core) u).reg 10#5 = _
    rw [Crypto.AES128CTR.RISCV64.run_keeps_register]
    · exact pub.status
    · decide +kernel
  · rw [run, Crypto.Poly1305.RISCV64.caller_return_stack, show u.reg 2#5 = _ from pub.stack]
  · rw [run, Crypto.Poly1305.RISCV64.caller_return_pc, show u.reg 2#5 = _ from pub.stack]
  · rw [run, Crypto.Poly1305.RISCV64.caller_return_memory]
  · intro slot member
    rw [run, Crypto.Poly1305.RISCV64.caller_return_slot _ _ _ member, frameSlotAddress, frameSlotAddress,
      show u.reg 2#5 = _ from pub.stack]
  · exact Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ (by decide +kernel)
  · exact Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ (by decide +kernel)

end Crypto.BlsKeyValidate.RISCV64
