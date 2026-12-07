import Models.SHA512BlocksImage
import Proofs.SHA512Block.RISCV64BorrowedSHA
import Proofs.SHA512Block.RISCV64RoundLoop
import Proofs.SHA512Block.RISCV64GroupSail

namespace Crypto.SHA512Block.RISCV64

open Crypto.Poly1305.RISCV64
open Crypto.RISCV64 (CPU Addr Access MemorySchedule)
open Crypto.RISCV64.SailPort

def roundLoopImage : List (Array UInt8) :=
  roundGroupImage ++ (Crypto.SHA512Blocks.Image.RISCV64.drop 392).take 2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem loop_paths_checked (k : Fin 8) :
    checkFragment roundLoopImage (0x8e * k.val) (roundOps k.val) = true := by
  fin_cases k <;> decide +kernel

set_option maxRecDepth 16384 in
theorem loop_tail_checked : checkFragment roundLoopImage 0x470 groupBackEdge = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem loop_scalar_checked :
    (roundLoopImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem decrement_decodes (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk roundLoopImage s 320 := by
  sail_decode16 (0x1d7d#16) in s under profile as polyInstruction
    agrees ((fun idx => decodeChunk roundLoopImage[idx]!) 320)

set_option maxRecDepth 20000 in
private theorem branch_decodes (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk roundLoopImage s 321 := by
  sail_decode32 (0xb80d17e3#32) in s under profile as polyInstruction
    agrees ((fun idx => decodeChunk roundLoopImage[idx]!) 321)

set_option maxRecDepth 16384 in
theorem loop_decode_at (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (inside : i < roundLoopImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk roundLoopImage s i := by
  by_cases inGroup : i < roundGroupImage.length
  · have starts : (List.range roundGroupImage.length) = checkedSHA512RoundGroupStarts :=
      Option.some.inj sha512roundgroupDecodeStartsComplete
    have known := sha512roundgroupDecodeAtStarts s profile i
      (starts ▸ List.mem_range.mpr inGroup)
    have parcel : roundLoopImage[i]! = roundGroupImage[i]! := by
      rw [getElem!_pos roundLoopImage i inside, getElem!_pos roundGroupImage i inGroup]
      exact List.getElem_append_left inGroup
    unfold ChunkImageDecodeAt at known ⊢
    rw [parcel]
    exact known
  · have groupLen : roundGroupImage.length = 320 := by decide +kernel
    have loopLen : roundLoopImage.length = 322 := by decide +kernel
    have part : i = 320 ∨ i = 321 := by omega
    rcases part with rfl | rfl
    · exact decrement_decodes s profile
    · exact branch_decodes s profile

theorem loop_scheduled_sail {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {ops : List Op} {events : List (List Access)}
    (path : ScheduledExecution roundLoopImage base env tick s ops events out)
    (facts : SailScheduleFacts roundLoopImage base env tick s ops)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ actual, OpSchedule polyInstruction Op.width Op.step Op.accesses env tick m s events actual out ∧
      StateAgrees actual out ∧ SystemRegistersAgree m actual :=
  path.to_sail facts loop_scalar_checked loop_decode_at board view

def iterateGroups : Nat → List Op
  | 0 => []
  | n + 1 => groupPrefix 8 ++ (groupBackEdge ++ iterateGroups n)

attribute [local irreducible] groupPrefix groupBackEdge

set_option maxRecDepth 8192 in
theorem loop_replay (n : Nat) (s : CPU) (small : n ≤ 10)
    (count : s.reg 26#5 = BitVec.ofNat 64 n)
    (image : loaded roundLoopImage s.pc s)
    (exec : CodeGrants roundLoopImage s.pc s)
    (grants : DataGrants (iterateGroups n) s) :
    ∃ events, Replay roundLoopImage s.pc s (iterateGroups n) events (runGroups n s) := by
  induction n generalizing s with
  | zero => exact ⟨[], .nil s⟩
  | succ n ih =>
    simp only [iterateGroups, dataGrants_append] at grants
    let group := execute (groupPrefix 8) s
    let next := execute groupBackEdge group
    have ctrl := group_control s
    have headCount : group.reg 26#5 = BitVec.ofNat 64 (n + 1) := ctrl.2.1.trans count
    have headPC : group.pc = s.pc + BitVec.ofNat 64 0x470 := ctrl.1
    obtain ⟨initial, ran⟩ := groupPrefix_replay_of_checked s 8 (by decide) loop_paths_checked image exec grants.1
    have ready := ran.keeps_code image exec
    obtain ⟨edge, backed⟩ := fragment_replay loop_tail_checked headPC ready.1 ready.2 grants.2.1
    have step := groupBackEdge_effect group n (by omega) headCount
    by_cases final : n = 0
    · subst n
      exact ⟨initial ++ (edge ++ []), ran.append (backed.append (.nil next))⟩
    · have back : next.pc = s.pc := by
        change (execute groupBackEdge group).pc = _
        rw [step.2.2.2, if_neg final, headPC, BitVec.add_assoc]
        simp
      have readyNext := backed.keeps_code ready.1 ready.2
      have nextImage : loaded roundLoopImage next.pc next := back ▸ readyNext.1
      have nextExec : CodeGrants roundLoopImage next.pc next := back ▸ readyNext.2
      obtain ⟨later, more⟩ := ih next (by omega) step.2.2.1 nextImage nextExec grants.2.2
      have fromBase : Replay roundLoopImage s.pc next (iterateGroups n) later (runGroups n next) :=
        back ▸ more
      exact ⟨initial ++ (edge ++ later), ran.append (backed.append fromBase)⟩

/-- The ten-group compression core executes in upstream Sail, refining the
eighty mathematical rounds in an unchanged RAM snapshot. -/
theorem eighty_rounds_sail (s : CPU) (count : s.reg 26#5 = 10#64)
    (image : loaded roundLoopImage s.pc s) (exec : CodeGrants roundLoopImage s.pc s)
    (grants : DataGrants (iterateGroups 10) s)
    (placement : ChunkCodePlacement roundLoopImage s.pc s.mem)
    (window : ∀ events, Replay roundLoopImage s.pc s (iterateGroups 10) events (runGroups 10 s) →
      ∀ step ∈ events, ∀ a ∈ step, a.isData = true → RAMWindow a.span.1 a.span.2)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ events actual, OpSchedule polyInstruction Op.width Op.step Op.accesses unchangedMemory 0
        m s events actual (runGroups 10 s) ∧
      StateAgrees actual (runGroups 10 s) ∧ SystemRegistersAgree m actual ∧
      workingState (runGroups 10 s) = groupReference (cursor s) (workingState s) 80 := by
  obtain ⟨events, replay⟩ := loop_replay 10 s (by decide) count image exec grants
  let scheduled := Crypto.SHA512Block.RISCV64.Replay.unchangedMemory replay 0
  have facts := scheduled.placement image placement (fun _ _ => trivial)
    (fun _ _ h => h) (window events replay)
  obtain ⟨actual, run, related, system⟩ := loop_scheduled_sail scheduled facts board view
  exact ⟨events, actual, run, related, system, (runGroups_effect 10 s (by decide) count).2.1⟩

set_option maxRecDepth 8192 in
theorem eighty_rounds_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (count : s.reg 26#5 = 10#64)
    (place : SegmentAccess roundLoopImage (iterateGroups 10) s (runGroups 10 s)) : ScopedSeedPhase scope s (runGroups 10 s) := by
  obtain ⟨events, path⟩ := loop_replay 10 s (by decide) count place.imageBytes place.executable place.grants
  exact ScopedSeedPhase.replay place path loop_scalar_checked loop_decode_at

end Crypto.SHA512Block.RISCV64
