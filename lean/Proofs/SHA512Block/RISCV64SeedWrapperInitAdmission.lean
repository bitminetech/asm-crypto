import Proofs.SHA512Block.RISCV64SeedInitAdmission
import Proofs.SHA512Block.RISCV64SeedWrapperSail
import Proofs.Poly1305.RISCV64MacStart

namespace Crypto.SHA512Block.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.Keccak256 (byteLength)
open Crypto.SHA512.RISCV64 (buffer pool)

private abbrev wrapperText := Crypto.SHA512SeedImage.RISCV64.entry
private abbrev initText := Crypto.SHA512SeedImage.RISCV64.init

def wrapperFrame (s : CPU) : Region := ⟨reservedStack s 208, 320⟩
def wrapperIV (s : CPU) : Region := ⟨s.pc + 2880#64, 64⟩

structure SeedWrapperInitMemory (s : CPU) : Prop where
  wrapper : CallerText wrapperText s.pc 88 s
  init : CallerText initText (s.pc + 96#64) 82 s
  alignedPC : s.pc.toNat % 8 = 0
  alignedSP : (s.reg 2#5).toNat % 16 = 0
  frameValid : (wrapperFrame s).Valid
  frameRAM : RAMWindow (wrapperFrame s).base 320
  frameWrite : s.mem.canWrite (wrapperFrame s).base 320 = true
  ivValid : (wrapperIV s).Valid
  ivRAM : RAMWindow (wrapperIV s).base 64
  ivRead : ∀ j < 64, s.mem.canRead ((wrapperIV s).base + BitVec.ofNat 64 j) 1 = true
  ivBytes : ∀ j : Fin 64, s.mem.read8 ((wrapperIV s).base + BitVec.ofNat 64 j.val) =
    Crypto.SHA512.RISCV64IV[j.val]!.toBitVec
  separate : (wrapperFrame s).Disjoint (wrapperIV s)

private theorem wrapperSavePacked : ∀ c ∈ seedWrapperSave, ChunkPacked c := by
  unfold ChunkPacked
  decide +kernel

private theorem wrapperInitArgsPacked : ∀ c ∈ seedWrapperInitImage, ChunkPacked c := by
  unfold ChunkPacked
  decide +kernel

private theorem slotIndex (slot : FrameSlot) (member : slot ∈ frameSlots) : slot.index < 13 := by
  have list : frameSlots.all (fun ss => decide (ss.index < 13)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp list slot member)

private theorem alignedFrame (s : CPU) (g : SeedWrapperInitMemory s) : (wrapperFrame s).base.toNat % 8 = 0 := by
  change (reservedStack s 208).toNat % 8 = 0
  rw [reservedStack, BitVec.toNat_sub]
  have head := g.alignedSP
  change (2 ^ 64 - 320 + (s.reg 2#5).toNat) % 2 ^ 64 % 8 = 0
  omega

private theorem saveGrants (s : CPU) (g : SeedWrapperInitMemory s) (a : Access)
    (present : a ∈ dataEvents (callerEnter 208) s) : a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  rw [caller_enter_data] at present
  obtain ⟨slot, member, rfl⟩ := List.mem_map.mp present
  have slotFits := slotIndex slot member
  have off : (savedOffset 208 slot).toNat % 8 = 0 := by
    rw [savedOffset, BitVec.toNat_ofNat]
    omega
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨aligned_add _ _ (alignedFrame s g) off, ?_⟩,
    g.frameRAM.offset (k := 208 + 8 * slot.index) (size := 8) (by omega) (by decide)⟩
  apply (allPerm_true_iff _ _ _ _).mpr
  intro j hj
  rw [savedOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (allPerm_true_iff _ _ _ _).mp g.frameWrite _ (by omega)

private theorem wrapperEntered_stack (s : CPU) : (seedWrapperEntered s).reg 2#5 = (wrapperFrame s).base := by
  unfold seedWrapperEntered CPU.reg
  rw [(caller_enter_execution s 208).1]
  change (s.put 2#5 (reservedStack s 208)).reg 2#5 = reservedStack s 208
  simp

private theorem toInit_mem (s : CPU) : (seedWrapperInitEntry s).mem = (seedWrapperEntered s).mem :=
  (seedWrapperInit_effect (seedWrapperEntered s)).1.mem

private theorem toInit_state (s : CPU) : buffer (seedWrapperInitEntry s) = (wrapperFrame s).base :=
  (seedWrapperInit_effect (seedWrapperEntered s)).1.ctx.trans (wrapperEntered_stack s)

private theorem toInit_iv (s : CPU) : pool (seedWrapperInitEntry s) = (wrapperIV s).base := by
  unfold pool wrapperIV
  rw [seedWrapperInit_pc, BitVec.add_assoc]
  rfl

private theorem ivCells (s : CPU) (g : SeedWrapperInitMemory s) (j : Fin 64) :
    (seedWrapperInitEntry s).mem.cells ((wrapperIV s).base + BitVec.ofNat 64 j.val) =
      s.mem.cells ((wrapperIV s).base + BitVec.ofNat 64 j.val) := by
  let p := (wrapperIV s).base + BitVec.ofNat 64 j.val
  have inside := caller_region_contains_offset _ g.ivValid j.val j.isLt
  let spills : Region := ⟨savedBase s, 104⟩
  have off : savedBase s = (wrapperFrame s).base + 208#64 := by
    unfold savedBase wrapperFrame reservedStack
    rw [show BitVec.ofNat 64 (208 + 112) = 112#64 + 208#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have placed : spills = Crypto.HMACSHA256.regionSlice (wrapperFrame s) 208 104 := by
    change Region.mk (savedBase s) 104 = _
    rw [off]
    rfl
  have valid : spills.Valid := placed.symm ▸ Crypto.HMACSHA256.regionSlice_valid _ 208 104 g.frameValid (by decide : 208 + 104 ≤ 320)
  have split : ¬spills.Contains p := by
    intro spill
    have frame := Crypto.HMACSHA256.regionSlice_inside _ _ _ g.frameValid (by decide : 208 + 104 ≤ 320) p
      (placed ▸ spill)
    exact g.separate p ⟨frame, inside⟩
  have disjoint := caller_outside_delta spills valid p split
  rw [toInit_mem, seedWrapperEntered, (caller_enter_execution s 208).2.2]
  exact writeWords_outside _ _ _ _ _ disjoint

structure SeedWrapperInitialization (s : CPU) where
  save : SegmentAccess seedWrapperSave (callerEnter 208) s (seedWrapperEntered s)
  args : SegmentAccess seedWrapperInitImage seedWrapperInit (seedWrapperEntered s) (seedWrapperInitEntry s)
  leaf : SegmentAccess initText Crypto.SHA512.rvOps (seedWrapperInitEntry s) (seedWrapperInitReturn s)
  data : SeedInitInput (seedWrapperInitEntry s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private def wrapperSaveFromMemory (s : CPU) (g : SeedWrapperInitMemory s) :
    SegmentAccess seedWrapperSave (callerEnter 208) s (seedWrapperEntered s) := by
  have wrapperLoaded : loaded ([] ++ seedWrapperSave ++ wrapperText.drop 14) s.pc s := by
    rw [List.nil_append, seedWrapperSave, List.take_append_drop]
    exact g.wrapper.loaded
  have pcEven : s.pc.toNat % 2 = 0 := by have same := g.alignedPC; omega
  exact segmentFromLoadedText s.pc [] seedWrapperSave (wrapperText.drop 14) (callerEnter 208)
    (by simp [byteLength]) pcEven wrapperLoaded 88 g.wrapper.ram g.wrapper.exec (by decide +kernel)
    wrapperSavePacked (fun a h => (saveGrants s g a h).1) (fun a h => (saveGrants s g a h).2)

private theorem wrapperSaveReplay (s : CPU) (g : SeedWrapperInitMemory s) :
    ∃ events, Replay seedWrapperSave s.pc s (callerEnter 208) events (seedWrapperEntered s) := by
  have save := wrapperSaveFromMemory s g
  exact fragment_replay (show checkFragment seedWrapperSave 0 (callerEnter 208) = true by decide +kernel)
    (by simp) save.imageBytes save.executable save.grants

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private def wrapperInitArgsFromMemory (s : CPU) (g : SeedWrapperInitMemory s) :
    SegmentAccess seedWrapperInitImage seedWrapperInit (seedWrapperEntered s) (seedWrapperInitEntry s) := by
  have save := wrapperSaveFromMemory s g
  have pcEven : s.pc.toNat % 2 = 0 := by have same := g.alignedPC; omega
  obtain ⟨_, saveReplay⟩ := wrapperSaveReplay s g
  have preserved := g.wrapper.replay saveReplay
  have enterPC : (seedWrapperEntered s).pc = s.pc + 28#64 := (caller_enter_execution s 208).2.1
  have enterEven : (seedWrapperEntered s).pc.toNat % 2 = 0 := by
    rw [enterPC, BitVec.toNat_add]
    change (s.pc.toNat + 28) % 2^64 % 2 = 0
    omega
  have fragment : wrapperText = wrapperText.take 14 ++ seedWrapperInitImage ++ wrapperText.drop 18 := rfl
  have noData (u : CPU) : dataEvents seedWrapperInit u = [] := rfl
  have noAccess (a : Access) (h : a ∈ dataEvents seedWrapperInit (seedWrapperEntered s)) : False := by
    rw [noData (seedWrapperEntered s)] at h
    exact List.not_mem_nil h
  exact segmentFromLoadedText s.pc (wrapperText.take 14) seedWrapperInitImage (wrapperText.drop 18) seedWrapperInit
      enterPC enterEven (fragment ▸ preserved.loaded) 88 preserved.ram preserved.exec (by decide +kernel)
      wrapperInitArgsPacked (fun a h => (noAccess a h).elim) (fun a h => (noAccess a h).elim)

private theorem wrapperInitArgsReplay (s : CPU) (g : SeedWrapperInitMemory s) :
    ∃ events, Replay seedWrapperInitImage (seedWrapperEntered s).pc (seedWrapperEntered s) seedWrapperInit events
      (seedWrapperInitEntry s) := by
  have a := wrapperInitArgsFromMemory s g
  exact fragment_replay (show checkFragment seedWrapperInitImage 0 seedWrapperInit = true by decide +kernel)
    (by simp) a.imageBytes a.executable a.grants

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private def wrapperInitLeafFromMemory (s : CPU) (g : SeedWrapperInitMemory s) :
    SegmentAccess initText Crypto.SHA512.rvOps (seedWrapperInitEntry s) (seedWrapperInitReturn s) := by
  obtain ⟨_, saveReplay⟩ := wrapperSaveReplay s g
  obtain ⟨_, argReplay⟩ := wrapperInitArgsReplay s g
  have initCode := g.init.replay saveReplay
  have pcEven : s.pc.toNat % 2 = 0 := by have same := g.alignedPC; omega
  have initPC := seedWrapperInit_pc s
  have exactCode := initPC.symm ▸ initCode.replay argReplay
  have alignedInit : (seedWrapperInitEntry s).pc.toNat % 2 = 0 := by
    rw [initPC, BitVec.toNat_add]
    change (s.pc.toNat + 96) % 2^64 % 2 = 0
    omega
  have alignedIV : (pool (seedWrapperInitEntry s)).toNat % 8 = 0 := by
    rw [toInit_iv]
    unfold wrapperIV
    rw [BitVec.toNat_add]
    have align := g.alignedPC
    change (s.pc.toNat + 2880) % 2^64 % 8 = 0
    omega
  have slotWrite : (seedWrapperInitEntry s).mem.canWrite (buffer (seedWrapperInitEntry s)) 72 = true := by
    rw [toInit_state, toInit_mem, seedWrapperEntered, (execute_grants (callerEnter 208) s _ 72).1]
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j hj
    exact (allPerm_true_iff _ _ _ _).mp g.frameWrite j (by omega)
  have slotRead : ∀ j < 64,
      (seedWrapperInitEntry s).mem.canRead (pool (seedWrapperInitEntry s) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    rw [toInit_iv, toInit_mem, seedWrapperEntered]
    exact (execute_grants (callerEnter 208) s _ 1).2 (g.ivRead j hj)
  have frameRam := g.frameRAM.offset (k := 0) (size := 72) (by decide) (by decide)
  exact seedInit_fromCaller _ ⟨exactCode, alignedInit, (toInit_state s).symm ▸ alignedFrame s g,
    alignedIV, (toInit_state s).symm ▸ (by simpa using frameRam), (toInit_iv s).symm ▸ g.ivRAM,
    slotWrite, slotRead⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem wrapperInitDataFromMemory (s : CPU) (g : SeedWrapperInitMemory s) :
    SeedInitInput (seedWrapperInitEntry s) := by
  have enterPC : (seedWrapperEntered s).pc = s.pc + 28#64 := (caller_enter_execution s 208).2.1
  have pcEven : s.pc.toNat % 2 = 0 := by have same := g.alignedPC; omega
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · intro i hi j
    rw [toInit_iv, toInit_state, BitVec.add_assoc, ← BitVec.ofNat_add]
    let p := (wrapperIV s).base + BitVec.ofNat 64 (8 * i + j.val)
    have room := j.isLt
    have member : (wrapperIV s).Contains p := caller_region_contains_offset _ g.ivValid _ (by change 8 * i + j.val < 64; omega)
    have outside := caller_outside_delta _ g.frameValid p (fun inside => g.separate p ⟨inside, member⟩)
    exact (by decide : 72 ≤ 320).trans outside
  · intro j
    rw [toInit_iv]
    exact (read8_of_cell _ (ivCells s g j)).trans (g.ivBytes j)
  · rw [seedWrapperInitEntry, (seedWrapperInit_effect (seedWrapperEntered s)).1.ra, enterPC,
      BitVec.add_assoc, BitVec.toNat_add]
    change (s.pc.toNat + 38) % 2^64 % 2 = 0
    omega

def seedWrapperInitialization_fromMemory (s : CPU) (g : SeedWrapperInitMemory s) : SeedWrapperInitialization s :=
  ⟨wrapperSaveFromMemory s g, wrapperInitArgsFromMemory s g, wrapperInitLeafFromMemory s g, wrapperInitDataFromMemory s g⟩

end Crypto.SHA512Block.RISCV64
