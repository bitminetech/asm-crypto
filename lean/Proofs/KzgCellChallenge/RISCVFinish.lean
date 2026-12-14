import Proofs.KzgCellChallenge.RISCVAfterHash
import Proofs.KzgCellChallenge.RISCVReturn

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg callerStack callerOutput)
open Crypto.Poly1305.RISCV64 (Op Replay loaded CodeGrants)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.RISCV64 (frameSlot restoredFrame restoredFrame_pc restoredFrame_sp restoredFrame_memory
  restoredFrame_slot frameSlot_index frameSlot_mem FrameSlot)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read read8_of_cell)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest.RISCV64 (encode)
open Crypto.Kzg.Challenge.RISCV64 (replay_permissions replay_readable)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

def saves (s : CPU) : Region := regionSlice (frame s) 480 112

theorem saves_base (s : CPU) : (saves s).base = s.reg 2#5 - 112#64 := by
  change s.reg 2#5 - 592#64 + 480#64 = _
  bv_omega

theorem after_digest_local {image : Image} {base : Addr} {c : FullInvocation image base}
    {s shaIn shaOut entry mid middle before : CPU} {head sha edge early body tail : List (List Access)}
    (ready : TranscriptReady c.toInvocation s) (h : NativeHashLinked c.toInvocation s shaIn shaOut head sha)
    (d : NativeDigestLinked c shaOut entry mid middle before edge early body tail) :
    ∀ p, ¬(c.args.work (c.cpu.reg 12#5)).Contains p →
      ¬(regionSlice (frame c.cpu) 0 480).Contains p → ¬(⟨c.cpu.reg 10#5, 32⟩ : Region).Contains p →
      before.mem.cells p = (framed c.cpu).mem.cells p := by
  obtain ⟨child, _, native⟩ := d.child
  let work := c.args.work (c.cpu.reg 12#5)
  let f := frame c.cpu
  have wm : work ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) f := by simp [work, f, exclusive]
  have fm : f ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) f := by simp [exclusive]
  have wv := c.geometry.valid _ (List.mem_append_right _ wm)
  have fv := c.geometry.valid _ (List.mem_append_right _ fm)
  intro p noWork noStack noOut
  have childStack :
      Crypto.Kzg.FrFromDigest.RISCV64.stackRegion entry = regionSlice f 256 224 := by
    have addr : entry.reg 2#5 - 224#64 = f.base + BitVec.ofNat 64 256 := by
      change entry.reg 2#5 - 224#64 = c.cpu.reg 2#5 - 592#64 + 256#64
      rw [d.abi.stack]
      bv_omega
    exact congrArg (fun a : Addr => (⟨a,224⟩ : Region)) addr
  have childOut : Crypto.Kzg.FrFromDigest.RISCV64.outputRegion entry = (⟨c.cpu.reg 10#5, 32⟩ : Region) :=
    congrArg (fun a : Addr => (⟨a,32⟩ : Region)) d.abi.output
  have inStack : ¬(Crypto.Kzg.FrFromDigest.RISCV64.stackRegion entry).Contains p := by
    rw [childStack]
    exact fun hit => noStack (Crypto.HMACSHA256.regionSlice_subset _ _ _ _ _ fv (by decide) (by decide)
      (by change _ ≤ 592; decide) _ hit)
  have callOut : callerOutput shaIn = c.args.digest (c.cpu.reg 12#5) :=
    congrArg (fun a : Addr => (⟨a,32⟩ : Region)) h.abi.output
  have shaFrame := h.result.frame p
    (fun hit => noStack (sha_stack h.abi ▸ hit))
    (fun hit => noWork (digest_inside wv p (by
      change (c.args.digest (c.cpu.reg 12#5)).Contains p
      rwa [← callOut])))
  have border : before.mem.cells p = entry.mem.cells p :=
    native.frame p (fun owned => owned.elim (fun hit => noOut (childOut ▸ hit)) inStack)
  rw [border, d.memory, shaFrame, h.memory]
  exact ready.outsideWork p noWork

structure Result {image : Image} {base : Addr} (c : FullInvocation image base) (s : CPU) : Prop where
  success : s.reg 10#5 = 0
  value : encode (readLimbs s.mem (c.cpu.reg 10#5)) = referenceBytes c.args.commitments c.args.entries
  pc : s.pc = c.cpu.reg 1#5
  sp : s.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, s.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  fixed : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → s.reg r = c.cpu.reg r
  frame : ∀ p, c.toInvocation.scope.protected p → ¬c.toInvocation.scope.exclusive p → s.mem.cells p = c.cpu.mem.cells p

theorem finish {image : Image} {base : Addr} {c : FullInvocation image base}
    {s shaIn shaOut entry mid middle before : CPU} {head sha edge early body tail : List (List Access)}
    (ready : TranscriptReady c.toInvocation s) (h : NativeHashLinked c.toInvocation s shaIn shaOut head sha)
    (d : NativeDigestLinked c shaOut entry mid middle before edge early body tail)
    {ops : List Op} {observed : List (List Access)} (prior : Replay image.chunks base c.cpu ops observed s) :
    ∃ out events, Replay image.chunks base before returnOps events out ∧ Result c out := by
  obtain ⟨child, projected, native⟩ := d.child
  let f := frame c.cpu
  let work := c.args.work (c.cpu.reg 12#5)
  let result : Region := ⟨c.cpu.reg 10#5, 32⟩
  let out := restoredFrame .key before
  have wm : work ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) f := by simp [work, exclusive]
  have fm : f ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) f := by simp [exclusive]
  have om : result ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) f := by simp [result, exclusive]
  have fv := c.geometry.valid _ (List.mem_append_right _ fm)
  have savedValid := regionSlice_valid f 480 112 fv (by change _ ≤ 592; decide)
  have keep := after_digest_local ready h d
  have sharedStable (p : Addr) (held : c.toInvocation.scope.shared p) : before.mem.cells p = c.cpu.mem.cells p := by
    obtain ⟨r, listed, here⟩ := held
    have noF : ¬f.Contains p := fun hit => c.geometry.readWrite _ fm _ listed p ⟨hit, here⟩
    exact (keep p (fun hit => c.geometry.readWrite _ wm _ listed p ⟨hit, here⟩)
      (fun hit => noF (regionSlice_inside _ _ _ fv (by change _ ≤ 592; decide) p hit))
      (fun hit => c.geometry.readWrite _ om _ listed p ⟨hit, here⟩)).trans
      (saved_frame_outside c.toInvocation p noF)
  have through := prior.append h.wrapper
  have permissions (p : Addr) : before.mem.perm p = c.cpu.mem.perm p :=
    (replay_permissions native.returnPath p).trans ((replay_permissions native.multiply p).trans
      ((replay_permissions native.wrapper p).trans ((replay_permissions d.edgePath p).trans
        ((h.path.perm p).trans (replay_permissions through p)))))
  have reads (p : Addr) (inside : f.Contains p) : before.mem.canRead p 1 = true :=
    replay_readable native.returnPath p 1 (replay_readable native.multiply p 1
      (replay_readable native.wrapper p 1 (replay_readable d.edgePath p 1
        ((h.path.permissions p 1).2 (replay_readable through p 1 (c.readable p (.inr ⟨_, fm, inside⟩)))))))
  have safe : before.mem.canRead (before.reg 2#5) 112 = true := by
    rw [d.sp, ← saves_base c.cpu]
    have held := caller_region_read before.mem (saves c.cpu) savedValid
      (fun p hit => reads p (regionSlice_inside _ _ _ fv (by change _ ≤ 592; decide) p hit))
      0 112 (by change _ ≤ 112; decide)
    simpa using held
  have aligned : (before.reg 2#5).toNat % 8 = 0 := by
    rw [d.sp]
    have a := Crypto.HMACSHA256.stackRegion_aligned _ 112 c.stackAligned
      (by decide) (by have := c.availableStack; omega)
    change (c.cpu.reg 2#5 - 112#64).toNat % 16 = 0 at a
    omega
  have code : loaded image.chunks base before := by
    intro j inside
    have listed : codeRegion image base ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)) := by simp [shared, codeRegions]
    have valid := c.geometry.valid _ (List.mem_append_left _ listed)
    have atCode := caller_region_contains_offset _ valid j (by change j < Crypto.Keccak256.byteLength image.chunks + 2; omega)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (sharedStable _ ⟨_, listed, atCode⟩))).trans (c.wrapper j inside)
  have exec : CodeGrants image.chunks base before := by
    refine ⟨c.toInvocation.wrapper_grants.align, ?_⟩
    unfold Arm64.Memory.canExec
    rw [allPerm_eq_of_perm permissions (·.x) _ _]
    exact c.toInvocation.wrapper_grants.executable
  obtain ⟨final, ran⟩ := return_path d.pc code exec aligned safe
  have slot (i : Fin 13) :
      before.mem.read64 (before.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) = c.cpu.reg (frameSlot i.val).register := by
    have equals : before.mem.read64 (before.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) =
        (framed c.cpu).mem.read64 (before.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [d.sp, ← saves_base c.cpu, BitVec.add_assoc, ← BitVec.ofNat_add]
      let p := (saves c.cpu).base + BitVec.ofNat 64 (8 * i.val + j.val)
      have here : (saves c.cpu).Contains p := caller_region_contains_offset _ savedValid _
        (by change _ < 112; have := i.isLt; have := j.isLt; omega)
      have within := regionSlice_inside _ _ _ fv (by change _ ≤ 592; decide) p here
      exact keep p (fun hit => c.geometry.workStack p ⟨hit, within⟩)
        (fun hit => regionSlices_disjoint _ _ _ _ _ fv (by decide) (by change _ ≤ 592; decide) p ⟨hit, here⟩)
        (fun hit => c.geometry.resultStack p ⟨hit, within⟩)
    rw [equals, d.sp]
    simpa only [framed, Crypto.HMACSHA256.RISCV64.HmacRoutine.frameSize,
      Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset, Nat.zero_add] using
        Crypto.HMACSHA256.RISCV64.enteredFrame_slot .key c.cpu i
  have partB := through.keeps_code c.wrapper c.toInvocation.wrapper_grants
  have throughDigest := Crypto.Kzg.Challenge.RISCV64.Digest.real_control native projected
  have digestEntryCode : loaded image.chunks base shaOut := by
    intro j inside
    have listed : codeRegion image base ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)) := by simp [shared, codeRegions]
    have valid := c.geometry.valid _ (List.mem_append_left _ listed)
    have place := caller_region_contains_offset _ valid j (by change j < Crypto.Keccak256.byteLength image.chunks + 2; omega)
    have ro : ¬c.toInvocation.scope.exclusive (base + BitVec.ofNat 64 j) := by
      rintro ⟨r, member, hit⟩
      exact c.geometry.readWrite r member _ listed _ ⟨hit, place⟩
    have src : (Crypto.RISCV64.callerOutput shaIn).Contains (base + BitVec.ofNat 64 j) →
        (c.args.work (c.cpu.reg 12#5)).Contains (base + BitVec.ofNat 64 j) := by
      have rel : Crypto.RISCV64.callerOutput shaIn = c.args.digest (c.cpu.reg 12#5) :=
        congrArg (fun a : Addr => (⟨a,32⟩ : Region)) h.abi.output
      rw [rel]
      exact digest_inside (c.geometry.valid _ (List.mem_append_right _ wm)) _
    have noStack : ¬(Crypto.RISCV64.callerStack shaIn).Contains (base + BitVec.ofNat 64 j) := by
      rw [sha_stack h.abi]
      exact fun hit => ro ⟨_, fm, regionSlice_inside _ _ _ fv (by change _ ≤ 592; decide) _ hit⟩
    have stable := h.result.frame _ noStack (fun hit => ro ⟨_, wm, src hit⟩)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ stable)).trans (partB.1 j inside)
  have digestExec : CodeGrants image.chunks base shaOut := by
    refine ⟨c.toInvocation.wrapper_grants.align, ?_⟩
    unfold Arm64.Memory.canExec
    rw [allPerm_eq_of_perm (fun p => (h.path.perm p).trans (replay_permissions through p)) (·.x) _ _]
    exact c.toInvocation.wrapper_grants.executable
  have success : out.reg 10#5 = 0 := by
    rw [Crypto.HMACSHA256.RISCV64.returned_other_register _ _ _ (by decide) (by decide +kernel)]
    have ok := native.result.success
    rw [native.projected] at ok
    exact ok
  refine ⟨out, final, ran, ⟨success, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [show out.mem = before.mem from restoredFrame_memory _ _]
    exact d.value
  · change (restoredFrame .key before).pc = _
    rw [restoredFrame_pc]
    change before.mem.read64 (before.reg 2#5 + 0#64) &&& ~~~(1 : Addr) = _
    have value : before.mem.read64 (before.reg 2#5 + 0#64) = c.cpu.reg 1#5 := slot 0
    rw [value]
    exact Crypto.Poly1305.RISCV64.align_link _ c.returnAligned
  · change (restoredFrame .key before).reg 2#5 = _
    rw [restoredFrame_sp, d.sp]
    exact BitVec.sub_add_cancel _ _
  · intro i
    have different : ∀ j : Fin 13, (frameSlot j.val).register ≠ 2#5 := by decide +kernel
    change (restoredFrame .key before).reg (frameSlot i.val).register = _
    rw [restoredFrame_slot _ _ _ (frameSlot_mem i) (different i), FrameSlot.address, frameSlot_index i]
    simpa only [Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset, Nat.zero_add] using slot i
  · intro r fixed
    have isFixed : r ∈ ([3#5, 4#5] : List Reg) := by rcases fixed with rfl | rfl <;> decide
    have untouch : r ∈ Crypto.RISCV64.untouchedABIRegs := by rcases fixed with rfl | rfl <;> decide
    exact (wrapper_fixed ran code exec r fixed).trans
      ((throughDigest.2.2.2 r isFixed).trans ((wrapper_fixed d.edgePath digestEntryCode digestExec r fixed).trans
        ((h.result.untouched r untouch).trans (wrapper_fixed through c.wrapper c.toInvocation.wrapper_grants r fixed))))
  · intro p use notWritten
    rw [show out.mem = before.mem from restoredFrame_memory _ _]
    exact sharedStable p (use.elim id (fun e => (notWritten e).elim))

end Crypto.Kzg.CellChallenge.RISCV64
