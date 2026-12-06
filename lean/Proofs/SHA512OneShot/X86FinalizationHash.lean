import Proofs.SHA512OneShot.X86FinalizationMemory

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Reference.SHA512Block (Block State compress)
open Crypto.SHA512Block.X86_64 (digestAddress inputHash hashAddress)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 read64_write64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (write64_cells_outside)

def finalHash (s : Cpu) : State :=
  ⟨s.mem.readSize .q (digestAddress s 0), s.mem.readSize .q (digestAddress s 1),
    s.mem.readSize .q (digestAddress s 2), s.mem.readSize .q (digestAddress s 3),
    s.mem.readSize .q (digestAddress s 4), s.mem.readSize .q (digestAddress s 5),
    s.mem.readSize .q (digestAddress s 6), s.mem.readSize .q (digestAddress s 7)⟩

theorem finalHash_word (s : Cpu) (i : Fin 8) :
    (finalHash s).words.get i = s.mem.readSize .q (digestAddress s i.val) := by
  fin_cases i <;> rfl

theorem inputHash_word (s : Cpu) (i : Fin 8) :
    (inputHash s).words.get i = s.mem.readSize .q (hashAddress s + BitVec.ofNat 64 (8 * i.val)) := by
  fin_cases i <;> rfl

structure OptionalHashInput (s : Cpu) (count : Val) (first : Block) : Prop where
  operands : OptionalInput s count first
  pushOutside : ∀ i j : Fin 8, 8 ≤
    (digestAddress s i.val + BitVec.ofNat 64 j.val - (s.regs.get .rsp - 8#64)).toNat
  clearOutside : ∀ i j : Fin 8, ∀ k < 14, 8 ≤
    (digestAddress s i.val + BitVec.ofNat 64 j.val - (s.regs.get .r12 + BitVec.ofNat 64 (8 * k))).toNat

theorem selectedClear (s : Cpu) (live : s.ms = none) :
    let out := step clearIndex s
    out.regs.get .rcx = 0#64 ∧ out.regs.get .r12 = s.regs.get .r12 ∧
      out.mem = s.mem ∧ out.rip = s.rip + 2#64 ∧ out.ms = none := by
  rw [clearIndex, step_xor_reg_reg _ _ _ live]
  simp [Regs.get_set_same, Regs.get_set_ne, Value.writeView, Value.trunc, live]

private theorem asCells (m m' : Mem) (p : Val) (same : m.read p = m'.read p) :
    (byteView m).cells p = (byteView m').cells p := by
  simp [byteView, Arm64.Memory.ofFn, same]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
attribute [local irreducible] runCompressor in
theorem readyLength_hash (s : Cpu) (count : Val) (first : Block) (ready : OptionalHashInput s count first) :
    finalHash (readyLength s (count &&& 127#64).toNat) =
      if (count &&& 127#64).toNat < 112 then finalHash s else compress first (finalHash s) := by
  let n := (count &&& 127#64).toNat
  let branch := chooseLength s
  let staged := readyLength s n
  have view : PadBranchView s branch count := padBranch_effect s count ready.operands.live ready.operands.len ready.operands.short
  have done : OptionalResult s staged := readyLength_result s count first ready.operands
  apply Crypto.Reference.SHA512Digest.stateWords_injective
  apply Vector.ext
  intro k hk
  let i : Fin 8 := ⟨k, hk⟩
  change (finalHash staged).words.get i = (if n < 112 then finalHash s else compress first (finalHash s)).words.get i
  have slot : digestAddress staged i.val = digestAddress s i.val := by simp [digestAddress, done.context]
  rw [finalHash_word, slot]
  by_cases small : n < 112
  · rw [show staged = branch from if_pos small, view.memory, if_pos small, finalHash_word]
  · rw [if_neg small]
    have long := Nat.le_of_not_gt small
    let entered := extraEntry s
    let returned := extraReturned s
    let cleared := afterClearIndex s
    have pc : branch.rip = s.rip + 14#64 := view.cursor.trans (by rw [if_neg small])
    have call := finalCall_effect branch 183#64 view.live (by rw [pc, BitVec.add_assoc, BitVec.add_assoc]; exact ready.operands.linked long)
    have result : CompressorResult entered returned [first] :=
      runCompressor_result entered [first] (ready.operands.compressed long)
    have clear := selectedClear returned result.live
    have buf : cleared.regs.get .r12 = s.regs.get .r12 :=
      clear.2.1.trans ((result.saved 2).trans (call.ptr.trans view.buffer))
    have returnPC : returned.rip = s.rip + 30#64 := by
      rw [show returned.rip = _ from result.cursor, show entered.mem = _ from call.memory, show entered.regs.get .rsp = _ from call.stack,
        read64_write64, pc, BitVec.add_assoc]
      rfl
    have clearPC : canonical cleared.rip = true := by
      rw [show cleared.rip = _ from clear.2.2.2.1, returnPC, BitVec.add_assoc]
      exact ready.operands.clear long
    have after := clearPrefix_effect cleared clear.1 clear.2.2.2.2 clearPC 14 (by decide)
    have address : hashAddress entered + BitVec.ofNat 64 (8 * i.val) = digestAddress s i.val := by
      unfold hashAddress digestAddress
      rw [show entered.regs.get .rdi = _ from call.hash, view.context]
    have checked : inputHash entered = finalHash s := by
      apply Crypto.Reference.SHA512Digest.stateWords_injective
      apply Vector.ext
      intro k hk
      let q : Fin 8 := ⟨k, hk⟩
      change (inputHash entered).words.get q = (finalHash s).words.get q
      rw [inputHash_word, finalHash_word, hashAddress, show entered.regs.get .rdi = _ from call.hash, view.context,
        show entered.mem = _ from call.memory, view.memory, view.stack, ← digestAddress,
        byteView_read64, byteView_read64, byteView_write64]
      apply read64_eq_of_cells
      intro j
      exact write64_cells_outside _ _ _ _ (ready.pushOutside q j)
    have digest : returned.mem.readSize .q (digestAddress s i.val) = (compress first (finalHash s)).words.get i := by
      simpa only [address, checked, List.foldl_cons, List.foldl_nil] using result.digest i
    rw [← digest]
    have frame : staged.mem = clearMemory returned.mem (s.regs.get .r12) 14 := by
      rw [show staged = clearPrefix cleared 14 from if_neg small, after.memory, buf, show cleared.mem = _ from clear.2.2.1]
    rw [frame, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    apply asCells
    exact clearMemory_outside _ _ _ _ (fun k hk => ready.clearOutside i j k hk)

end Crypto.SHA512OneShot.X86_64
