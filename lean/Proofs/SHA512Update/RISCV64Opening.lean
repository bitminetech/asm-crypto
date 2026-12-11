import Proofs.SHA512Update.RISCV64RefillSail
import Proofs.SHA512Block.RISCV64SeedUpdateCallSail

namespace Crypto.SHA512Update.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (callerEnter execute caller_enter_execution savedBase reservedStack)
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512Blocks.RISCV64.Caller (updateDescriptorImage updateDescriptorCode updateDescriptorChecked updateDescriptorBound)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells writeWords_word)

def opened (s : CPU) := execute (callerEnter 0) s
def described (s : CPU) := execute updateDescriptorCode (opened s)

structure Opening (base : Addr) (s : CPU) where
  pc : s.pc = base
  save : SegmentAccess seedUpdateSaveImage (callerEnter 0) s (opened s)
  descriptor : SegmentAccess updateDescriptorImage updateDescriptorCode (opened s) (described s)
  offset : ∀ i : Fin 8, 104 ≤ (s.reg 11#5 + 8#64 + BitVec.ofNat 64 i.val - savedBase s).toNat
  length : ∀ i : Fin 8, 104 ≤ (s.reg 11#5 + 16#64 + BitVec.ofNat 64 i.val - savedBase s).toNat
  count : ∀ i : Fin 8, 104 ≤ (s.reg 10#5 + 64#64 + BitVec.ofNat 64 i.val - savedBase s).toNat

structure Described (base : Addr) (s t : CPU) : Prop where
  cursor : t.pc = base + (if fill s = 0#64 then 138#64 else 60#64)
  stack : t.reg 2#5 = s.reg 2#5 - 112#64
  context : t.reg 8#5 = s.reg 10#5
  source : t.reg 9#5 = seedUpdateInput s
  remaining : t.reg 18#5 = messageCount s
  filled : t.reg 19#5 = fill s
  memory : t.mem = (opened s).mem.write64 (s.reg 10#5 + 64#64) (oldCount s + messageCount s)
  total : t.mem.read64 (s.reg 10#5 + 64#64) = oldCount s + messageCount s

theorem opened_cells (s : CPU) (p : Addr) (away : 104 ≤ (p - savedBase s).toNat) :
    (opened s).mem.cells p = s.mem.cells p := by
  unfold opened
  rw [(caller_enter_execution s 0).2.2]
  exact writeWords_outside _ _ _ 13 _ away

theorem opened_register (s : CPU) (r : Reg) (away : r ≠ 2#5) : (opened s).reg r = s.reg r := by
  have same : (opened s).reg r = (s.put 2#5 (reservedStack s 0)).reg r := by
    unfold opened CPU.reg
    rw [(caller_enter_execution s 0).1]
  rw [same, Crypto.RISCV64.reg_put, if_neg away]
  by_cases zero : r = 0
  · subst r
    exact (Crypto.RISCV64.reg_zero s).symm
  · rw [if_neg zero]

theorem described_replays {scope : BorrowScope} {base : Addr} {s : CPU} (g : Opening base s) :
    ScopedPolyPhase scope s (described s) ∧ Described base s (described s) := by
  let mid := opened s
  have pre := ScopedPolyPhase.segment (scope := scope) g.save save_checked.1 save_checked.2 seedUpdateSave_decode
  have post := ScopedPolyPhase.segment (scope := scope) g.descriptor
    updateDescriptorChecked.1 updateDescriptorChecked.2 updateDescriptorBound
  have regs := caller_enter_execution s 0
  have sp : mid.reg 2#5 = s.reg 2#5 - 112#64 := by
    have model : mid.reg 2#5 = (s.put 2#5 (reservedStack s 0)).reg 2#5 := by
      unfold mid opened CPU.reg
      rw [regs.1]
    rw [model, Crypto.RISCV64.reg_put]
    rfl
  have midPC : mid.pc = s.pc + 28#64 := regs.2.1
  have context := opened_register s 10#5 (by decide)
  have descriptor := opened_register s 11#5 (by decide)
  have countWord : oldCount mid = oldCount s := by
    unfold oldCount
    rw [context]
    exact read64_eq_of_cells _ (fun i => opened_cells s _ (g.count i))
  have bytes : messageCount mid = messageCount s := by
    unfold messageCount
    rw [descriptor]
    exact read64_eq_of_cells _ (fun i => opened_cells s _ (g.length i))
  have data : seedUpdateInput mid = seedUpdateInput s := by
    unfold seedUpdateInput
    rw [descriptor, read64_eq_of_cells (s.reg 11#5 + 8#64) (fun i => opened_cells s _ (g.offset i))]
  have fillWord : fill mid = fill s := congrArg (· &&& 127#64) countWord
  have phase := front_effect mid
  have totalMem : (described s).mem = mid.mem.write64 (s.reg 10#5 + 64#64) (oldCount s + messageCount s) := by
    unfold described
    rw [phase.memory, context, countWord, bytes]
  refine ⟨pre.trans post, ?_, phase.stack.trans sp, phase.context.trans context, phase.source.trans data,
    phase.remaining.trans bytes, phase.filled.trans fillWord, totalMem, ?_⟩
  · unfold described
    rw [phase.cursor, midPC, g.pc, fillWord, BitVec.add_assoc]
    split <;> rfl
  · rw [totalMem]
    have stored := writeWords_word mid.mem (s.reg 10#5 + 64#64)
      (fun _ => oldCount s + messageCount s) 1 0 (by decide) (by decide)
    simpa only [writeWords, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using stored

theorem described_cells {base : Addr} {s : CPU} (opening : Opening base s) (p : Addr)
    (save : 104 ≤ (p - savedBase s).toNat)
    (count : 8 ≤ (p - (s.reg 10#5 + 64#64)).toNat) :
    (described s).mem.cells p = s.mem.cells p := by
  have effect := (described_replays (scope := ⟨fun _ => False, fun _ => False⟩) opening).2
  rw [effect.memory]
  have outside := writeWords_outside (opened s).mem (s.reg 10#5 + 64#64)
    (fun _ => oldCount s + messageCount s) 1 p count
  have same := outside.trans (opened_cells s p save)
  simpa only [writeWords, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same

end Crypto.SHA512Update.RISCV64
