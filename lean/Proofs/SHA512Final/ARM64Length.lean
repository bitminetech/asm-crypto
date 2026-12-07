import Proofs.SHA512Final.ARM64LongPadding
import Proofs.SHA512Blocks.ARM64OrdinaryLengthSite

namespace Crypto.SHA512Final.ARM64

open Crypto.ARM64.Imported
  (caller_region_contains_offset caller_outside_delta caller_region_write runDecoded)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Blocks.ARM64 (Subcall returned)
open Crypto.SHA512Blocks.ARM64.Caller
open Crypto.SHA512OneShot.ARM64 (clearIndex clearPrefix_effect LengthGrants)

private theorem countOutsideBuffer (p : Word) (j : Fin 8) :
    128 ≤ (p + 64#64 + BitVec.ofNat 64 j.val - (p + 72#64)).toNat := by
  have cancel (p k : Word) : p + 64#64 + k - (p + 72#64) = k - 8#64 := by bv_omega
  rw [cancel]
  exact (show ∀ k : Fin 8, 128 ≤ (BitVec.ofNat 64 k.val - 8#64).toNat by decide +kernel) j

private theorem countInContext {base s input} (entry : BorrowEntry base s input) (j : Fin 8) :
    (stateRegion s).Contains (s.readReg64 .x0 + 64#64 + BitVec.ofNat 64 j.val) := by
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ entry.stateValid _ (by
    change 64 + j.val < 200
    have := j.isLt
    omega)

private theorem selected_count {base s input} (entry : BorrowEntry base s input) (tail : TailLoaded s input) :
    (selected s input).mem.read64 (s.readReg64 .x0 + 64#64) = input.count := by
  apply Eq.trans _ entry.count
  apply read64_eq_of_cells
  intro j
  exact (padding_replays entry.toOpeningEntry tail).other _ (countInContext entry j) (countOutsideBuffer _ j)

theorem blocksFrame (s : Arm64.State) (admitted : Subcall s 1#64) (p : Word)
    (work : 640 ≤ (p - (s.sp - 640#64)).toNat)
    (hash : 64 ≤ (p - Crypto.SHA512Block.ARM64.hashAddress s).toNat) :
    (returned s 1).mem.cells p = s.mem.cells p := by
  have count : (1#64 : Word).toNat = 1 := rfl
  have same := admitted.result.outside p work hash
  exact (congrArg (fun n => (returned s n).mem.cells p) count).symm.trans same

private theorem clearIndex_shape (s : Arm64.State) :
    (runDecoded clearIndex s).sp = s.sp ∧
      (runDecoded clearIndex s).readReg64 .x19 = s.readReg64 .x19 ∧
      (runDecoded clearIndex s).readReg64 .x20 = s.readReg64 .x20 := ⟨rfl, rfl, rfl⟩

structure LengthState (s out : Arm64.State) (input : Input) : Prop where
  stack : out.sp = s.sp - 96#64
  context : out.readReg64 .x19 = s.readReg64 .x0
  digest : out.readReg64 .x20 = s.readReg64 .x1
  buffer : out.readReg64 .x21 = s.readReg64 .x0 + 72#64
  count : out.mem.read64 (s.readReg64 .x0 + 64#64) = input.count

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem length_state {base s input} (entry : BorrowEntry base s input) (tail : TailLoaded s input) :
    LengthState s (beforeLength s input.count) input := by
  let chosen := selected s input
  have selection := padding_replays entry.toOpeningEntry tail
  have count := selected_count entry tail
  by_cases short : input.count.toNat % 128 < 112
  · rw [show beforeLength s input.count = chosen from if_pos short]
    exact ⟨selection.stack, selection.state, selection.digest, selection.buffer, count⟩
  · have long := Nat.le_of_not_gt short
    let next := extraEntry chosen
    let output := afterExtra s input
    let indexed := runDecoded clearIndex output
    obtain ⟨site, admitted⟩ := extra_borrow entry tail long
    have position := selection.pc.trans (congrArg ((base + 464#64) + ·) (if_neg short))
    have effect := extraEntry_effect chosen position
    have result := admitted.result
    have buffer : output.readReg64 .x21 = s.readReg64 .x0 + 72#64 :=
      (result.registers.regs 21 (by decide)).trans
        ((show next.readReg64 .x21 = chosen.readReg64 .x21 from rfl).trans selection.buffer)
    have ctx : output.readReg64 .x19 = s.readReg64 .x0 :=
      (result.registers.regs 19 (by decide)).trans
        ((show next.readReg64 .x19 = chosen.readReg64 .x19 from rfl).trans selection.state)
    have digest : output.readReg64 .x20 = s.readReg64 .x1 :=
      (result.registers.regs 20 (by decide)).trans
        ((show next.readReg64 .x20 = chosen.readReg64 .x20 from rfl).trans selection.digest)
    have outputKeeps (p : Word) (work : 640 ≤ (p - (next.sp - 640#64)).toNat)
        (hash : 64 ≤ (p - Crypto.SHA512Block.ARM64.hashAddress next).toNat) :
        output.mem.cells p = chosen.mem.cells p := by
      have returnedState : output = returned next 1 := rfl
      have stayed : output.mem.cells p = (returned next 1).mem.cells p :=
        congrArg (fun st : Arm64.State => st.mem.cells p) returnedState
      have compressed := blocksFrame next admitted p work hash
      have unchanged : next.mem.cells p = chosen.mem.cells p :=
        congrArg (fun m : Arm64.Memory => m.cells p) effect.memory
      exact stayed.trans (compressed.trans unchanged)
    have clear := (before_length_replays entry tail).2 long
    have setting := clearPrefix_effect indexed (indexEffects output).2.1 (clearReady output clear) 14 (by decide)
    have memory : (clearExtraBuffer output).mem =
        Crypto.HMACSHA256.ARM64.writeWords output.mem (s.readReg64 .x0 + 72#64) (fun _ => 0#64) 14 := by
      exact setting.memory.trans
        (congrArg₂ (fun m p => Crypto.HMACSHA256.ARM64.writeWords m p (fun _ => 0#64) 14)
          (indexEffects output).1 ((indexEffects output).2.2.trans buffer))
    rw [show beforeLength s input.count = clearExtraBuffer output from if_neg short]
    have index := clearIndex_shape output
    have outputStack : output.sp = next.sp := result.stack
    refine ⟨setting.stack.trans (index.1.trans (outputStack.trans site.stack)),
      setting.context.trans (index.2.1.trans ctx), setting.output.trans (index.2.2.trans digest),
      setting.buffer.trans ((indexEffects output).2.2.trans buffer), ?_⟩
    apply Eq.trans _ count
    apply read64_eq_of_cells
    intro j
    let p := s.readReg64 .x0 + 64#64 + BitVec.ofNat 64 j.val
    have clearKeeps := writeWords_outside output.mem (s.readReg64 .x0 + 72#64) (fun _ => 0#64) 14 p
      ((by decide : 112 ≤ 128).trans (countOutsideBuffer _ j))
    have inState : (stateRegion s).Contains p := countInContext entry j
    have offFrame : ¬(blockFrame s).Contains p := by
      intro inside
      exact entry.stateFullStack p ⟨inState, regionSlice_inside _ 0 640 entry.stackValid
        (by change 0 + 640 ≤ 736; decide) p inside⟩
    have valid := regionSlice_valid (stackRegion s) 0 640 entry.stackValid (by change 0 + 640 ≤ 736; decide)
    have work : 640 ≤ (p - (next.sp - 640#64)).toNat := by
      rw [site.stack, BitVec.sub_sub, show (96#64 + 640#64 : Word) = 736#64 from rfl]
      have distance := caller_outside_delta (blockFrame s) valid p offFrame
      change 640 ≤ (p - (s.sp - 736#64 + 0#64)).toNat at distance
      simpa only [BitVec.add_zero] using distance
    have hash : 64 ≤ (p - Crypto.SHA512Block.ARM64.hashAddress next).toNat := by
      change 64 ≤ (p - next.readReg64 .x0).toNat
      rw [site.context]
      have cancel (x k : Word) : x + 64#64 + k - x = 64#64 + k := by bv_omega
      change 64 ≤ (s.readReg64 .x0 + 64#64 + BitVec.ofNat 64 j.val - s.readReg64 .x0).toNat
      rw [cancel]
      exact (show ∀ k : Fin 8, 64 ≤ (64#64 + BitVec.ofNat 64 k.val).toNat by decide +kernel) j
    have outputCell := outputKeeps p work hash
    exact (congrArg (fun m : Arm64.Memory => m.cells p) memory).trans (clearKeeps.trans outputCell)

theorem length_grants {base s input} (entry : BorrowEntry base s input) (tail : TailLoaded s input) :
    LengthGrants (beforeLength s input.count) input.count := by
  let out := beforeLength s input.count
  have state := length_state entry tail
  obtain ⟨_, path⟩ := (before_length_replays entry tail).1.path
  have write (off : Nat) (fits : off + 8 ≤ 200) :
      out.mem.canWrite (s.readReg64 .x0 + BitVec.ofNat 64 off) 8 = true :=
    path.keepsWritable _ _ (caller_region_write s.mem (stateRegion s) entry.stateValid entry.stateWrite off 8 fits)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [state.context]
    exact state.count
  · rw [state.context]
    exact path.keepsReadable _ _ entry.countRead
  · rw [state.buffer, BitVec.add_assoc]
    exact write 184 (by decide)
  · rw [state.buffer, BitVec.add_assoc]
    exact write 192 (by decide)

end Crypto.SHA512Final.ARM64
