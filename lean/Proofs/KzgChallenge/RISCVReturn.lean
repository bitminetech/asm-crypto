import Proofs.KzgChallenge.RISCVAfterHash

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Baseline
open Crypto.Poly1305.RISCV64 (Op Replay execute observations loaded CodeGrants DataGrants align_link)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (restoredFrame restoredFrame_pc restoredFrame_sp restoredFrame_memory restoredFrame_slot
  returned_other_register frameSlot frameSlot_index frameSlot_mem enteredFrame_slot returnCode)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read read8_of_cell)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest.RISCV64 (encode)
open Crypto.Keccak256 (byteLength)

def savedRegion (s : CPU) : Region := regionSlice (ownedStack s) 480 112

private theorem saved_base (s : CPU) : (savedRegion s).base = s.reg 2#5 - 112#64 := by
  change s.reg 2#5 - 592#64 + BitVec.ofNat 64 480 = s.reg 2#5 - 112#64
  bv_omega

theorem epilogue_ready (s : CPU) (aligned : (s.reg 2#5).toNat % 8 = 0)
    (safe : s.mem.canRead (s.reg 2#5) 112 = true) :
    DataGrants ((returnCode .key).map fun i => Op.core (.core i)) s := by
  apply data_grants
  rw [occurrences_lift, Crypto.HMACSHA256.RISCV64.return_events]
  intro event present a member kind
  simp only [Crypto.HMACSHA256.RISCV64.epilogueEvents, Crypto.HMACSHA256.RISCV64.spillEvents,
    Crypto.HMACSHA256.RISCV64.frameSlots, Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
  all_goals try solve | change false = true at kind; contradiction
  all_goals
    simp only [if_neg False.elim, Nat.zero_add]
    apply Crypto.HMACSHA256.RISCV64.read_of_grant aligned _ _ safe <;> decide

private theorem fixed_wrapper_ops (image : Image) :
    image.chunks.all (fun chunk =>
      ((Crypto.Poly1305.RISCV64.decodeChunk chunk).map fun op =>
        op.target != some 3#5 && op.target != some 4#5).getD false) = true := by
  cases image <;> decide +kernel

theorem wrapper_fixed {image : Image} {base : Addr} {s out : CPU} {ops : List Op} {seen : List (List Access)}
    (ran : Replay image.chunks base s ops seen out) (code : loaded image.chunks base s)
    (text : CodeGrants image.chunks base s) (r : Reg) (fixed : r = 3#5 ∨ r = 4#5) :
    out.reg r = s.reg r := by
  induction ran with
  | nil => rfl
  | @step s out op ops events fetched grants rest ih =>
    let off := (s.pc - base).toNat
    have pc : s.pc = base + BitVec.ofNat 64 off := (Crypto.ARM64.Imported.address_reconstruct _ _).symm
    have atSite : Crypto.Poly1305.RISCV64.decodeAt image.chunks off = some op := by
      cases h : Crypto.Poly1305.RISCV64.decodeAt image.chunks off with
      | none =>
        change (Crypto.Poly1305.RISCV64.decodeAt image.chunks off).bind
          (fun expected => Crypto.Poly1305.RISCV64.decodeChunk
            (Crypto.Keccak256.fetchBytes (fun a => UInt8.ofBitVec (s.mem.read8 a)) s.pc expected.width)) =
              some op at fetched
        rw [h] at fetched
        cases fetched
      | some expect =>
        have exactFetch := Crypto.Poly1305.RISCV64.fetch_loaded code pc (s.pc - base).isLt h
        rw [fetched] at exactFetch
        rw [← Option.some.inj exactFetch]
    obtain ⟨site⟩ := Crypto.Poly1305.RISCV64.sail_parsed_site atSite
    have member : site.bytes ∈ image.chunks :=
      (congrArg (fun bytes => site.bytes ∈ bytes) site.partition).mpr (by simp)
    have check := List.all_eq_true.mp (fixed_wrapper_ops image) site.bytes member
    rw [site.decoded] at check
    simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, bne_iff_ne] at check
    have kept : op.target ≠ some r := by rcases fixed with rfl | rfl; exact check.1; exact check.2
    exact (ih (Crypto.Poly1305.RISCV64.loaded_after_instruction code text grants) (text.keep op)).trans
      (op.keeps_register _ _ kept)

structure Result {image : Image} {base : Addr} (c : FullInvocation image base) (out : CPU) : Prop where
  success : out.reg 10#5 = 0
  value : encode (readLimbs out.mem (resultRegion c.cpu).base) = referenceBytes c.blob c.commitment
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  fixed : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r
  frame : ∀ p, (scope image base c.cpu).protected p → ¬(scope image base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

def finishOps (image : Image) : List Op :=
  fragmentOps image .success ++ fragmentOps image .exit

theorem skip_short (image : Image) (s : CPU) :
    execute (fragmentOps image .success) s = s.advance 4 := by
  rw [(Qualified.capacity_ops image).2.2]
  rfl

structure Finish {image : Image} {base : Addr} (c : FullInvocation image base)
    (before out : CPU) (trace : List (List Access)) : Prop where
  path : Replay image.chunks base before (finishOps image) trace out
  count : trace.length = 16
  result : Result c out

set_option maxHeartbeats 5500000 in
theorem finish {image : Image} {base : Addr} {c : FullInvocation image base}
    {workspace shaEntry hashed callee middle final before : CPU}
    {ops edgeOps : List Op} {head sha edge early body childTail : List (List Access)}
    {h : HashPath c.toInvocation workspace ops head sha shaEntry hashed}
    {child : Digest.ChildInvocation (digestBase image base)}
    (d : DigestPath c h child edgeOps edge early body childTail callee middle final before) :
    ∃ out trace, Finish c before out trace := by
  let original := c.toInvocation
  have sm : ownedStack c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have w : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have o : resultRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have sv := c.valid _ (List.mem_append_right _ sm)
  have shared (p : Addr) (held : (scope image base c.cpu).shared p) :
      before.mem.cells p = c.cpu.mem.cells p := by
    obtain ⟨r, mem, inside⟩ := held
    have noStack : ¬(ownedStack c.cpu).Contains p := fun h => c.borrow _ sm _ mem p ⟨h, inside⟩
    exact (d.frame p (fun h => c.borrow _ w _ mem p ⟨h, inside⟩)
      (fun h => noStack (regionSlice_inside _ _ _ sv (by change _ ≤ 592; decide) p h))
      (fun h => c.borrow _ o _ mem p ⟨h, inside⟩)).trans (saved_frame_outside original p noStack)
  have keepPermissions (p : Addr) : before.mem.perm p = c.cpu.mem.perm p :=
    (replay_permissions d.digest.returnPath p).trans ((replay_permissions d.digest.multiply p).trans
      ((replay_permissions d.digest.wrapper p).trans ((replay_permissions d.edgePath p).trans
      ((h.serial.perm p).trans (replay_permissions h.wrapper p)))))
  have code : loaded image.chunks base before := by
    intro i hi
    have mem : codeRegion image base ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
    have v := c.valid _ (List.mem_append_left _ mem)
    have inCode := caller_region_contains_offset (codeRegion image base) v i (by change _ < byteLength image.chunks + 2; omega)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (shared _ ⟨_, mem, inCode⟩))).trans (c.wrapper i hi)
  have exec : CodeGrants image.chunks base before := by
    refine ⟨original.wrapper_grants.align, ?_⟩
    unfold Arm64.Memory.canExec
    rw [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm keepPermissions (·.x) _ _]
    exact original.wrapper_grants.executable
  have reads (p : Addr) (inside : (ownedStack c.cpu).Contains p) :
      before.mem.canRead p 1 = true := by
    have atEntry := c.readable p (.inr ⟨_, sm, inside⟩)
    exact replay_readable d.digest.returnPath p 1
      (replay_readable d.digest.multiply p 1 (replay_readable d.digest.wrapper p 1
        (replay_readable d.edgePath p 1 ((h.serial.permissions p 1).2 (replay_readable h.wrapper p 1 atEntry)))))
  have savedValid := regionSlice_valid (ownedStack c.cpu) 480 112 sv (by change _ ≤ 592; decide)
  have wordReads : before.mem.canRead (before.reg 2#5) 112 = true := by
    rw [d.stack, ← saved_base c.cpu]
    have h := caller_region_read before.mem (savedRegion c.cpu) savedValid
      (fun p hit => reads p (regionSlice_inside _ _ _ sv (by change _ ≤ 592; decide) p hit))
      0 112 (by change _ ≤ 112; decide)
    simpa using h
  have aligned : (before.reg 2#5).toNat % 8 = 0 := by
    rw [d.stack]
    have h := Crypto.HMACSHA256.stackRegion_aligned (c.cpu.reg 2#5) 112 c.stackAligned (by decide)
      (by have := c.availableStack; omega)
    change (c.cpu.reg 2#5 - 112#64).toNat % 16 = 0 at h
    omega
  have skip : DataGrants (fragmentOps image .success) before := by
    rw [(Qualified.capacity_ops image).2.2]
    exact ⟨rfl, trivial⟩
  obtain ⟨branch, jumped⟩ := fetched_fragment image base .success before d.returned code exec skip
  rw [skip_short] at jumped
  obtain ⟨nextCode, nextExec⟩ := jumped.keeps_code code exec
  let release := before.advance 4
  have pc : release.pc = base + BitVec.ofNat 64 Fragment.exit.offset := by
    change before.pc + 4#64 = _
    rw [d.returned, BitVec.add_assoc]
    rfl
  have data : DataGrants (fragmentOps image .exit) release := by
    have same : fragmentOps image .exit = (returnCode .key).map (fun op => Op.core (.core op)) := by
      unfold fragmentOps
      rw [exit_decode]
      rfl
    rw [same]
    exact epilogue_ready release aligned wordReads
  obtain ⟨events, exitRun⟩ := fetched_fragment image base .exit release pc nextCode nextExec data
  rw [Qualified.restore_execution] at exitRun
  have ran := jumped.append exitRun
  let out := restoredFrame .key release
  have success : out.reg 10#5 = 0 := by
    rw [returned_other_register _ _ _ (by decide) (by decide +kernel)]
    have ok := d.digest.result.success
    rw [d.digest.projected] at ok
    exact ok
  have word (i : Fin 13) : before.mem.read64 (before.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.reg (frameSlot i.val).register := by
    have same : before.mem.read64 (before.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) =
        (framed c.cpu).mem.read64 (before.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [d.stack, ← saved_base c.cpu, BitVec.add_assoc, ← BitVec.ofNat_add]
      let p := (savedRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val + j.val)
      have hit : (savedRegion c.cpu).Contains p := caller_region_contains_offset _ savedValid _
        (by change _ < 112; have := i.isLt; have := j.isLt; omega)
      have area := regionSlice_inside _ _ _ sv (by change _ ≤ 592; decide) p hit
      have noHash : ¬(regionSlice (ownedStack c.cpu) 0 480).Contains p := fun there =>
        regionSlices_disjoint _ _ _ _ _ sv (by decide) (by change _ ≤ 592; decide) p ⟨there, hit⟩
      exact d.frame p (fun there => c.stackWork p ⟨area, there⟩) noHash
        (fun there => c.stackResult p ⟨area, there⟩)
    rw [same, d.stack]
    simpa only [framed, Crypto.HMACSHA256.RISCV64.HmacRoutine.frameSize,
      Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset,
      Nat.zero_add] using Crypto.HMACSHA256.RISCV64.enteredFrame_slot .key c.cpu i
  have link : out.pc = c.cpu.reg 1#5 := by
    rw [restoredFrame_pc]
    change before.mem.read64 (before.reg 2#5 + 0#64) &&& ~~~(1 : Addr) = _
    rw [show before.mem.read64 (before.reg 2#5 + 0#64) = c.cpu.reg 1#5 from word 0]
    exact align_link _ c.returnAligned
  have stack : out.reg 2#5 = c.cpu.reg 2#5 := by
    rw [restoredFrame_sp]
    change before.reg 2#5 + 112#64 = _
    rw [d.stack]
    change c.cpu.reg 2#5 - 112#64 + 112#64 = _
    rw [BitVec.sub_add_cancel]
  have restored (i : Fin 13) :
      out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register := by
    have fixed : ∀ j : Fin 13, (frameSlot j.val).register ≠ 2#5 := by decide +kernel
    rw [restoredFrame_slot _ _ _ (frameSlot_mem i) (fixed i)]
    simp only [Crypto.HMACSHA256.RISCV64.FrameSlot.address, frameSlot_index, Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset, Nat.zero_add]
    exact word i
  have memory : out.mem = before.mem := restoredFrame_memory .key release
  have value : encode (readLimbs out.mem (resultRegion c.cpu).base) = referenceBytes c.blob c.commitment := by
    rw [memory]
    exact d.value
  refine ⟨out, branch ++ events, ran, ran.event_count.trans ?_, success, value, link, stack, restored, ?_, ?_⟩
  · cases image <;> decide +kernel
  · intro r pointer
    have a := wrapper_fixed h.wrapper c.wrapper original.wrapper_grants r pointer
    have b := h.result.untouched r (by rcases pointer with rfl | rfl <;> decide)
    have beforeDigest : loaded image.chunks base hashed := by
      intro i inside
      have mem : codeRegion image base ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
      have valid := c.valid _ (List.mem_append_left _ mem)
      have contains := caller_region_contains_offset (codeRegion image base) valid i (by change _ < byteLength image.chunks + 2; omega)
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ (hash_shared h _ ⟨_, mem, contains⟩))).trans (c.wrapper i inside)
    have hashCode : CodeGrants image.chunks base hashed := by
      refine ⟨original.wrapper_grants.align, ?_⟩
      unfold Arm64.Memory.canExec
      rw [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm
        (fun p => (h.serial.perm p).trans (replay_permissions h.wrapper p)) (·.x) _ _]
      exact original.wrapper_grants.executable
    have e := wrapper_fixed d.edgePath beforeDigest hashCode r pointer
    have f := (Digest.real_control d.digest d.projected).2.2.2 r (by rcases pointer with rfl | rfl <;> decide)
    have g := wrapper_fixed ran code exec r pointer
    exact g.trans (f.trans (e.trans (b.trans a)))
  · intro p held outside
    change out.mem.cells p = _
    rw [memory]
    exact shared p (held.elim id fun h => (outside h).elim)

end Crypto.Kzg.Challenge.RISCV64
