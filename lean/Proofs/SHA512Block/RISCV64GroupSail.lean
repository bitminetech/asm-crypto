import Proofs.SHA512Block.RISCV64GroupFrame
import Proofs.SHA512Block.RISCV64FirstRoundSail
import Proofs.SHA512Block.SailSHA512RoundGroupDecode

namespace Crypto.SHA512Block.RISCV64

open Crypto.Poly1305.RISCV64
open Crypto.RISCV64 (Addr CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Reference.SHA512Block (round)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem group_paths_checked (k : Fin 8) :
    checkFragment roundGroupImage (0x8e * k.val) (roundOps k.val) = true := by
  fin_cases k <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem groupPrefix_pc (s : CPU) (k : Fin 8) :
    (execute (groupPrefix k.val) s).pc = s.pc + BitVec.ofNat 64 (0x8e * k.val) := by
  have linear : ∀ i : Fin 8, (groupPrefix i.val).all Op.linear = true := by decide +kernel
  have length : ∀ i : Fin 8, ((groupPrefix i.val).map Op.width).sum = 0x8e * i.val := by
    decide +kernel
  rw [run_linear_pc _ _ (linear k), length k]

theorem groupPrefix_replay_of_checked {image : List (Array UInt8)} (s : CPU)
    (n : Nat) (bound : n ≤ 8)
    (checked : ∀ k : Fin 8, checkFragment image (0x8e * k.val) (roundOps k.val) = true)
    (bytes : loaded image s.pc s) (exec : CodeGrants image s.pc s)
    (data : DataGrants (groupPrefix n) s) :
    ∃ events, Replay image s.pc s (groupPrefix n) events (execute (groupPrefix n) s) := by
  induction n with
  | zero => exact ⟨[], .nil s⟩
  | succ n ih =>
    rw [groupPrefix, execute_append]
    have grants := (dataGrants_append (groupPrefix n) (roundOps n) s).mp data
    obtain ⟨front, history⟩ := ih (by omega) grants.1
    let middle := execute (groupPrefix n) s
    have entry := history.keeps_code bytes exec
    have location : middle.pc = s.pc + BitVec.ofNat 64 (0x8e * n) :=
      groupPrefix_pc s ⟨n, by omega⟩
    obtain ⟨suffix, ran⟩ := fragment_replay (checked ⟨n, by omega⟩)
      location entry.1 entry.2 grants.2
    exact ⟨front ++ suffix, history.append ran⟩

theorem groupPrefix_replay (s : CPU) (n : Nat) (bound : n ≤ 8)
    (bytes : loaded roundGroupImage s.pc s) (exec : CodeGrants roundGroupImage s.pc s)
    (data : DataGrants (groupPrefix n) s) :
    ∃ events, Replay roundGroupImage s.pc s (groupPrefix n) events (execute (groupPrefix n) s) :=
  groupPrefix_replay_of_checked s n bound group_paths_checked bytes exec data

set_option maxRecDepth 16384 in
theorem group_scalar_checked :
    (roundGroupImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem group_scheduled_sail {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {events : List (List Access)}
    (path : ScheduledExecution roundGroupImage base env tick s (groupPrefix 8) events out)
    (facts : SailScheduleFacts roundGroupImage base env tick s (groupPrefix 8))
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ actual, OpSchedule polyInstruction Op.width Op.step Op.accesses env tick m s events actual out ∧
      StateAgrees actual out ∧ SystemRegistersAgree m actual := by
  apply path.to_sail facts group_scalar_checked _ board view
  intro machine i profile inside
  apply sha512roundgroupDecodeAtStarts machine profile i
  have starts : (List.range roundGroupImage.length) = checkedSHA512RoundGroupStarts :=
    Option.some.inj sha512roundgroupDecodeStartsComplete
  rw [← starts]
  exact List.mem_range.mpr inside

end Crypto.SHA512Block.RISCV64
