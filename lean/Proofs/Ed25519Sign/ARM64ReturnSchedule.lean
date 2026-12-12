import Proofs.Ed25519Sign.ARM64ReturnAccess
import Proofs.Ed25519Sign.ARM64LinkedStage
import Proofs.Ed25519PointEncode.ARM64Platform

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256 (regionSlice stackRegion_valid regionSlice_valid regionSlice_inside stackRegion_slice
  regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_outside savedRegister)
open Crypto.Poly1305.ARM64 (Replay localInstruction fragment_replay NativeABIFields)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Ed25519.PublicKey.ARM64 (PublicKeyABI)
open Crypto.Ed25519.PointEncode.ARM64 (platformStraightLine platformCompose)

set_option maxRecDepth 14000

structure ReturnInput (base : Word) (root s : State) (scope : BorrowScope) : Prop where
  pc : s.pc = base + 236#64
  initialLive : root.status = .Running
  running : s.status = .Running
  code : (program base).CodeLoaded s.mem
  codeOwned : ∀ i < 300, scope.protected (base + BitVec.ofNat 64 i)
  frame : HashStack root.sp s.mem
  frameOwned : ∀ p, (localFrame root.sp).Contains p → scope.exclusive p
  rsp : s.sp = root.sp - 576#64
  destination : (⟨writeDestination s, 64⟩ : Region).Valid
  outputSeparate : (localFrame root.sp).Disjoint ⟨writeDestination s, 64⟩
  outputOwned : ∀ p, (⟨writeDestination s, 64⟩ : Region).Contains p → scope.exclusive p
  outputWrite : ∀ p, (⟨writeDestination s, 64⟩ : Region).Contains p → s.mem.canWrite p 1 = true
  savedWords : ∀ i : Fin 12, s.mem.read64 (s.sp + 480#64 + BitVec.ofNat 64 (8 * i.val)) =
    root.readReg64 (savedRegister i.val)

private theorem rSlice {root s : State} {base scope} (q : ReturnInput base root s scope) :
    regionSlice (localFrame root.sp) 1280 32 = ⟨s.sp + 64#64, 32⟩ := by
  rw [localFrame, stackRegion_slice _ _ _ _ (by decide), q.rsp]
  congr 1
  bv_omega

private theorem savedSlice {root s : State} {base scope} (q : ReturnInput base root s scope) :
    regionSlice (localFrame root.sp) 1696 96 = ⟨s.sp + 480#64, 96⟩ := by
  rw [localFrame, stackRegion_slice _ _ _ _ (by decide), q.rsp]
  congr 1
  bv_omega

private theorem writeReady {root s : State} {base scope} (q : ReturnInput base root s scope) :
    WriteResultAccess s := by
  have frame := stackRegion_valid root.sp 1792 q.frame.space
  refine ⟨?_, ?_, ?_⟩
  · apply beq_iff_eq.mpr
    change s.sp &&& 15#64 = 0#64
    rw [q.rsp]
    exact Crypto.Ed25519.PublicKey.ARM64.subAligned _ 576 (by have := q.frame.space; omega) (by decide) q.frame.aligned
  · intro i
    let src : Region := ⟨writeSource s, 32⟩
    have eq : regionSlice (localFrame root.sp) 1280 32 = src := rSlice q
    have valid : src.Valid := eq ▸ regionSlice_valid _ _ _ frame (by decide : 1280 + 32 ≤ 1792)
    have h : ∀ p, src.Contains p → s.mem.canRead p 1 = true := fun p hit =>
      q.frame.readable p (regionSlice_inside _ _ _ frame (by decide : 1280 + 32 ≤ 1792) p (eq ▸ hit))
    exact caller_region_read _ _ valid h _ _ (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)
  · intro i
    exact caller_region_write _ _ q.destination q.outputWrite _ _ (by change 8 * i.val + 8 ≤ 64; have := i.isLt; omega)

private theorem copyKeeps {root s : State} {base scope} (q : ReturnInput base root s scope)
    (p : Word) (outside : ¬(⟨writeDestination s, 32⟩ : Region).Contains p) :
    (runDecoded writeResult s).mem.cells p = s.mem.cells p := by
  have valid : (⟨writeDestination s, 32⟩ : Region).Valid := by
    have limit := q.destination
    unfold Region.Valid at limit ⊢
    simp only at limit ⊢
    omega
  rw [(writeResult_effect s (writeReady q)).copied]
  exact writeWords_outside _ _ _ 4 p (caller_outside_delta _ valid _ outside)

private theorem frameReady {root s : State} {base scope} (q : ReturnInput base root s scope) :
    SavedFrame root (runDecoded writeResult s) := by
  have effect := writeResult_effect s (writeReady q)
  have frame := stackRegion_valid root.sp 1792 q.frame.space
  have valid : (⟨s.sp + 480#64, 96⟩ : Region).Valid :=
    (savedSlice q) ▸ regionSlice_valid _ _ _ frame (by decide : 1696 + 96 ≤ 1792)
  have held (i : Fin 12) (j : Nat) (fits : j < 8) :
      (localFrame root.sp).Contains (s.sp + 480#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply regionSlice_inside _ 1696 96 frame (by decide : 1696 + 96 ≤ 1792)
    change (regionSlice (localFrame root.sp) 1696 96).Contains _
    rw [savedSlice q]
    exact caller_region_contains_offset _ valid _ (by change 8 * i.val + j < 96; have := i.isLt; omega)
  have untouched (i : Fin 12) : CellsOnRange (runDecoded writeResult s).mem s.mem
      (s.sp + 480#64 + BitVec.ofNat 64 (8 * i.val)) 8 := by
    intro j hj
    apply copyKeeps q
    intro hit
    apply q.outputSeparate _ ⟨held i j hj, ?_⟩
    unfold Region.Contains at hit ⊢
    simp only at hit ⊢
    omega
  refine ⟨effect.stack.trans q.rsp, ?_, ?_, ?_⟩
  · rw [effect.stack, q.rsp, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have eq : -576#64 + 480#64 = -96#64 := by decide
    rw [eq, ← BitVec.sub_eq_add_neg]
    exact beq_iff_eq.mpr (Crypto.Ed25519.PublicKey.ARM64.subAligned _ 96
      (by have := q.frame.space; omega) (by decide) q.frame.aligned)
  · intro i
    rw [effect.stack]
    refine (canRead_cells_eq _ _ _ _ (untouched i)).trans ?_
    exact caller_region_read _ _ valid (fun p hit => q.frame.readable p
      (regionSlice_inside _ _ _ frame (by decide : 1696 + 96 ≤ 1792) p ((savedSlice q) ▸ hit))) _ _
      (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  · intro i
    rw [effect.stack]
    exact (readSized_cells_eq _ _ _ .X64 false (untouched i)).trans (q.savedWords i)

private theorem replayEvents {p s out code events} (path : Replay p s code events out) :
    events = decodedEvents code s := by
  induction path with
  | nil => rfl
  | step _ _ _ _ ih => simp only [decodedEvents, ih, Crypto.ChaCha20.ARM64.execute]

private theorem replayLocal {base s out code events}
    (path : Replay (program base) s code events out)
    (allowed : code.all localInstruction = true) : LinkedExecution (rootImage base) s events out := by
  induction path with
  | nil state live => exact .nil state live
  | step live listed fetched _ ih =>
    rw [List.all_cons, Bool.and_eq_true] at allowed
    exact .step (routine := ()) (.localStep allowed.1) live listed fetched (ih allowed.2)

private theorem returnOwnership {root s : State} {base scope} (q : ReturnInput base root s scope)
    (e : InstructionObservation) (seen : e ∈ returnTrace s.pc s.sp (writeDestination s) (root.readReg64 .lr)) :
    CallAccess scope (observedAccessEvent e) := by
  obtain ⟨⟨i, iBound, site⟩, touches⟩ := returnTrace_access _ _ _ _ e seen
  have frame := stackRegion_valid root.sp 1792 q.frame.space
  have nonce (k j : Nat) (kBound : k < 4) (jBound : j < 8) :
      scope.protected (s.sp + 64#64 + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j) := by
    apply Or.inr
    apply q.frameOwned
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply regionSlice_inside _ 1280 32 frame (by decide : 1280 + 32 ≤ 1792)
    change (regionSlice (localFrame root.sp) 1280 32).Contains _
    rw [rSlice q]
    exact caller_region_contains_offset _
      ((rSlice q) ▸ regionSlice_valid _ _ _ frame (by decide : 1280 + 32 ≤ 1792)) _
      (by change 8 * k + j < 32; omega)
  have stack (k j : Nat) (kBound : k < 12) (jBound : j < 8) :
      scope.protected (s.sp + 480#64 + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j) := by
    apply Or.inr
    apply q.frameOwned
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply regionSlice_inside _ 1696 96 frame (by decide : 1696 + 96 ≤ 1792)
    change (regionSlice (localFrame root.sp) 1696 96).Contains _
    rw [savedSlice q]
    exact caller_region_contains_offset _
      ((savedSlice q) ▸ regionSlice_valid _ _ _ frame (by decide : 1696 + 96 ≤ 1792)) _
      (by change 8 * k + j < 96; omega)
  refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
  · rintro p (⟨j, jBound, rfl⟩ | ⟨a, present, read, j, jBound, rfl⟩)
    · rw [site, q.pc, BitVec.add_assoc, ← BitVec.ofNat_add, ← show BitVec.ofNat 64 236 = 236#64 from rfl,
        BitVec.add_assoc, ← BitVec.ofNat_add]
      exact q.codeOwned _ (by omega)
    · obtain ⟨k, size, ⟨kBound, address, write⟩ | ⟨kBound, address, write⟩ | ⟨kBound, address, write⟩⟩ := touches a present
      · rw [write] at read; contradiction
      · rw [size] at jBound
        rw [address]
        exact nonce k j kBound jBound
      · rw [size] at jBound
        rw [address]
        exact stack k j kBound jBound
  · rintro p ⟨a, present, write, j, jBound, rfl⟩
    obtain ⟨k, size, ⟨kBound, address, marker⟩ | ⟨kBound, address, marker⟩ | ⟨kBound, address, marker⟩⟩ := touches a present
    · rw [size] at jBound
      rw [address, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact q.outputOwned _ (caller_region_contains_offset _ q.destination _ (by change 8 * k + j < 64; omega))
    · rw [marker] at write; contradiction
    · rw [marker] at write; contradiction

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem return_scheduled {root s : State} {base scope} (q : ReturnInput base root s scope)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) :
    ∃ out, (∀ fpcr, Schedule env tick ⟨s, fpcr⟩
       (returnTrace s.pc s.sp (writeDestination s) (root.readReg64 .lr)) ⟨out, fpcr⟩) ∧
      PublicKeyABI root out ∧ NativeABIFields s out ∧
      (∀ i : Fin 32, out.mem.read8 (writeDestination s + BitVec.ofNat 64 i.val) =
        s.mem.read8 (writeSource s + BitVec.ofNat 64 i.val)) ∧
      (∀ p, scope.protected p → ¬(⟨writeDestination s, 32⟩ : Region).Contains p →
        out.mem.cells p = s.mem.cells p) ∧
      ∀ e ∈ returnTrace s.pc s.sp (writeDestination s) (root.readReg64 .lr), CallAccess scope (observedAccessEvent e) := by
  let marked := runDecoded writeResult s
  let serial := runDecoded restore marked
  have copyAllowed : writeResult.all localInstruction = true := by decide +kernel
  have restoreAllowed : restore.all localInstruction = true := by decide +kernel
  have write := writeReady q
  have copy := writeResult_effect s write
  have abi := restore_effect root marked (copy.live.trans (q.running.trans q.initialLive.symm)) copy.status (frameReady q)
  obtain ⟨front, copyPath⟩ := fragment_replay write_result_decodes q.pc q.code (copy.live.trans q.running)
  have secondPC : marked.pc = base + BitVec.ofNat 64 268 := by
    rw [copy.pc, q.pc, BitVec.add_assoc]
    rfl
  obtain ⟨tail, restorePath⟩ := fragment_replay restore_decodes secondPC
    (copyPath.keeps_code copyAllowed q.code) (abi.1.live.trans q.initialLive)
  have same : front ++ tail = returnTrace s.pc s.sp (writeDestination s) (root.readReg64 .lr) := by
    rw [replayEvents copyPath, replayEvents restorePath, copyTrace_shape s write, restoreTrace_shape (frameReady q)]
    unfold returnTrace
    rw [copy.pc, copy.stack]
  have native := (replayLocal copyPath copyAllowed).append (replayLocal restorePath restoreAllowed)
  obtain ⟨out, run, cpu, cells⟩ := native.scheduled_owned env
    (fun e h => returnOwnership q e (same ▸ h)) tick s rfl (fun _ _ => rfl)
  have reg (r : Reg) : out.readReg64 r = serial.readReg64 r := by
    rw [← projection_read64 out, ← cpu, projection_read64]
  have heldOut (i : Fin 32) := q.outputOwned _
    (caller_region_contains_offset _ q.destination i.val (by change i.val < 64; have := i.isLt; omega))
  refine ⟨out, fun fpcr => same ▸ Schedule.ofLocal run (fun e h => returnOwnership q e (same ▸ h)) fpcr,
    ⟨(congrArg State.sp cpu).symm.trans abi.1.stack, (congrArg State.pc cpu).symm.trans abi.1.link,
      fun i => (reg _).trans (abi.1.regs i), (reg _).trans abi.1.status, (congrArg State.status cpu).symm.trans abi.1.live⟩,
    ?_, ?_, ?_, returnOwnership q⟩
  · have platform := platformCompose (platformStraightLine writeResult s (by decide +kernel))
        (platformStraightLine restore marked (by decide +kernel))
    exact ⟨(reg .x18).trans platform.platform,
      (congrArg State.vregs cpu).symm.trans platform.vectors, (congrArg State.fpsr cpu).symm.trans platform.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans platform.tls⟩
  · intro i
    rw [read8_of_cell _ (cells _ (.inr (heldOut i))).symm, abi.2]
    exact writeResult_byte s write i
  · intro p held outside
    exact (cells p held).symm.trans (by rw [abi.2]; exact copyKeeps q p outside)

#print axioms return_scheduled

end Crypto.Ed25519.Sign.ARM64
