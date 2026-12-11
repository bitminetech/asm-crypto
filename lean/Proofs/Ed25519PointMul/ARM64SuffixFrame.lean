import Proofs.Ed25519PointMul.ARM64WorkspaceTransport

namespace Crypto.Ed25519.PointMul.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.PublicKey.ARM64
  (SelectInput selectPrefix selectPrefix_effect selectWord scalarAddress scalarSelected afterMulLatch mulLatch_effect
    selectedFieldWord)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

private def keepsPointers (op : Instr) : Prop := ∀ s : State,
  (execInstWithSvc noSyscalls op s).readReg64 .x19 = s.readReg64 .x19 ∧
  (execInstWithSvc noSyscalls op s).readReg64 .x20 = s.readReg64 .x20

private theorem listKeepsPointers (code : List Instr) (has : ∀ op ∈ code, keepsPointers op)
    (s : State) :
    (runDecoded code s).readReg64 .x19 = s.readReg64 .x19 ∧
    (runDecoded code s).readReg64 .x20 = s.readReg64 .x20 := by
  induction code generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons op rest ih =>
    obtain ⟨x19, x20⟩ := has op (by simp) s
    obtain ⟨later19, later20⟩ := ih (fun i h => has i (List.mem_cons_of_mem _ h)) (execInstWithSvc noSyscalls op s)
    exact ⟨later19.trans x19, later20.trans x20⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem maskKeeps (op : Instr) (h : op ∈ mulMaskCode) : keepsPointers op := by
  simp only [mulMaskCode, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro s
    simp only [execInstWithSvc, execBitfield, evalBitfield, execLdr, execLogicalImm, evalLogical,
      execDataProc2, execAddSubImm, evalAddSub, execMoveWide, evalAddrMode]
    repeat' split
    all_goals try exact ⟨rfl, rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem selectKeeps (op : Instr) (h : op ∈ mulSelectWord) : keepsPointers op := by
  simp only [mulSelectWord, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro s
    simp only [execInstWithSvc, execLdr, execAddSubImm, evalAddSub, execLogicalShift, evalLogical, execStr, evalAddrMode]
    repeat' split
    all_goals simp (config := {decide := true}) [State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.advancePC, State.setPC, State.setMem, State.setStatus, State.setPState, RegFile.read, RegFile.write]

private theorem selectKeepsResult (s : State) (n : Nat) :
    (selectPrefix s n).readReg64 .x19 = s.readReg64 .x19 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (listKeepsPointers mulSelectWord selectKeeps (selectPrefix s n)).1.trans ih

structure SuffixFrame (s out : State) (i : Fin 256) : Prop where
  pc : out.pc = if 0 < i.val then s.pc - 28#64 else s.pc + 76#64
  running : out.status = s.status
  result : out.readReg64 .x19 = s.readReg64 .x19
  scalar : out.readReg64 .x20 = s.readReg64 .x20
  outside : ∀ p, ¬(⟨s.sp, 128⟩ : Region).Contains p → out.mem.cells p = s.mem.cells p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem suffixFrame {s : State} (fit : s.sp.toNat + 128 ≤ 2^64)
    (read : s.mem.canRead (scalarAddress s) 1 = true)
    (ready : SelectInput (maskReady s) (!scalarSelected s)) (i : Fin 256)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    SuffixFrame s (afterMulLatch (selectPrefix (maskReady s) 16)) i := by
  let masked := maskReady s
  let selected := selectPrefix masked 16
  have mask := mulMask_effect s read
  have select := selectPrefix_effect masked _ ready 16 (by decide)
  have latch := mulLatch_effect selected i (select.index.trans (mask.index.trans index))
  refine ⟨?_, latch.status.trans (select.status.trans mask.status), ?_, ?_, ?_⟩
  · rw [latch.pc, select.pc, mask.pc, if_neg (by decide : ¬ 16 < 16)]
    split <;> bv_omega
  · have keep := listKeepsPointers mulMaskCode maskKeeps s
    rw [armMask_shape] at keep
    exact latch.result.trans ((selectKeepsResult masked 16).trans keep.1)
  · have keep := listKeepsPointers mulMaskCode maskKeeps s
    rw [armMask_shape] at keep
    exact latch.scalar.trans (select.scalar.trans keep.2)
  · intro p outside
    rw [latch.mem, select.memory, mask.mem, mask.stack]
    have offset := caller_outside_delta ⟨s.sp, 128⟩ fit p outside
    exact writeWords_outside _ _ _ 16 p offset

end Crypto.Ed25519.PointMul.ARM64
