import Proofs.SHA512Block.RISCV64SeedInitAdmission
import Proofs.SHA512Blocks.RISCV64SeedWrapper
import Proofs.Poly1305.RISCV64MacStart
import Proofs.SHA512Blocks.RISCV64OrdinaryEntry

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.SHA512Block.RISCV64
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

private abbrev wrapperText := Crypto.SHA512CallerRebindImage.RISCV64.entry
private abbrev initText := Crypto.SHA512SeedImage.RISCV64.init

def wrapperFrame (s : CPU) : Region := ⟨reservedStack s 208, 320⟩
def wrapperIV (s : CPU) : Region := ⟨s.pc + 2968#64, 64⟩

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

private theorem wrapperEntered_stack (s : CPU) : (wrapperEntered s).reg 2#5 = (wrapperFrame s).base := by
  unfold wrapperEntered CPU.reg
  rw [(caller_enter_execution s 208).1]
  change (s.put 2#5 (reservedStack s 208)).reg 2#5 = reservedStack s 208
  simp

private theorem ordinary_init_pc (s : CPU) : (initEntry s).pc = s.pc + 96#64 := by
  rw [initEntry, (seedWrapperInit_effect _).1.pc, wrapperEntered,
    (caller_enter_execution s 208).2.1, BitVec.add_assoc]
  rfl

private theorem toInit_mem (s : CPU) : (initEntry s).mem = (wrapperEntered s).mem :=
  (seedWrapperInit_effect (wrapperEntered s)).1.mem

private theorem toInit_state (s : CPU) : buffer (initEntry s) = (wrapperFrame s).base :=
  (seedWrapperInit_effect (wrapperEntered s)).1.ctx.trans (wrapperEntered_stack s)

private theorem toInit_iv (s : CPU) : pool (initEntry s) = (wrapperIV s).base := by
  unfold pool wrapperIV
  rw [ordinary_init_pc, BitVec.add_assoc]
  rfl

private theorem ivCells (s : CPU) (g : SeedWrapperInitMemory s) (j : Fin 64) :
    (initEntry s).mem.cells ((wrapperIV s).base + BitVec.ofNat 64 j.val) =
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
  rw [toInit_mem, wrapperEntered, (caller_enter_execution s 208).2.2]
  exact writeWords_outside _ _ _ _ _ disjoint

structure SeedWrapperInitialization (s : CPU) where
  save : SegmentAccess seedWrapperSave (callerEnter 208) s (wrapperEntered s)
  args : SegmentAccess seedWrapperInitImage seedWrapperInit (wrapperEntered s) (initEntry s)
  leaf : SegmentAccess initText Crypto.SHA512.rvOps (initEntry s) (initialized s)
  data : SeedInitInput (initEntry s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private def wrapperSaveFromMemory (s : CPU) (g : SeedWrapperInitMemory s) :
    SegmentAccess seedWrapperSave (callerEnter 208) s (wrapperEntered s) := by
  have wrapperLoaded : loaded ([] ++ seedWrapperSave ++ wrapperText.drop 14) s.pc s := by
    have prefixBytes : seedWrapperSave = wrapperText.take 14 := by decide +kernel
    rw [List.nil_append, prefixBytes, List.take_append_drop]
    exact g.wrapper.loaded
  have pcEven : s.pc.toNat % 2 = 0 := by have same := g.alignedPC; omega
  exact segmentFromLoadedText s.pc [] seedWrapperSave (wrapperText.drop 14) (callerEnter 208)
    (by simp [byteLength]) pcEven wrapperLoaded 88 g.wrapper.ram g.wrapper.exec (by decide +kernel)
    wrapperSavePacked (fun a h => (saveGrants s g a h).1) (fun a h => (saveGrants s g a h).2)

private theorem wrapperSaveReplay (s : CPU) (g : SeedWrapperInitMemory s) :
    ∃ events, Replay seedWrapperSave s.pc s (callerEnter 208) events (wrapperEntered s) := by
  have save := wrapperSaveFromMemory s g
  exact fragment_replay (show checkFragment seedWrapperSave 0 (callerEnter 208) = true by decide +kernel)
    (by simp) save.imageBytes save.executable save.grants

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private def wrapperInitArgsFromMemory (s : CPU) (g : SeedWrapperInitMemory s) :
    SegmentAccess seedWrapperInitImage seedWrapperInit (wrapperEntered s) (initEntry s) := by
  have save := wrapperSaveFromMemory s g
  have pcEven : s.pc.toNat % 2 = 0 := by have same := g.alignedPC; omega
  obtain ⟨_, saveReplay⟩ := wrapperSaveReplay s g
  have preserved := g.wrapper.replay saveReplay
  have enterPC : (wrapperEntered s).pc = s.pc + 28#64 := (caller_enter_execution s 208).2.1
  have enterEven : (wrapperEntered s).pc.toNat % 2 = 0 := by
    rw [enterPC, BitVec.toNat_add]
    change (s.pc.toNat + 28) % 2^64 % 2 = 0
    omega
  have fragment : wrapperText = wrapperText.take 14 ++ seedWrapperInitImage ++ wrapperText.drop 18 := rfl
  have noData (u : CPU) : dataEvents seedWrapperInit u = [] := rfl
  have noAccess (a : Access) (h : a ∈ dataEvents seedWrapperInit (wrapperEntered s)) : False := by
    rw [noData (wrapperEntered s)] at h
    exact List.not_mem_nil h
  exact segmentFromLoadedText s.pc (wrapperText.take 14) seedWrapperInitImage (wrapperText.drop 18) seedWrapperInit
      enterPC enterEven (fragment ▸ preserved.loaded) 88 preserved.ram preserved.exec (by decide +kernel)
      wrapperInitArgsPacked (fun a h => (noAccess a h).elim) (fun a h => (noAccess a h).elim)

private theorem wrapperInitArgsReplay (s : CPU) (g : SeedWrapperInitMemory s) :
    ∃ events, Replay seedWrapperInitImage (wrapperEntered s).pc (wrapperEntered s) seedWrapperInit events
      (initEntry s) := by
  have a := wrapperInitArgsFromMemory s g
  exact fragment_replay (show checkFragment seedWrapperInitImage 0 seedWrapperInit = true by decide +kernel)
    (by simp) a.imageBytes a.executable a.grants

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private def wrapperInitLeafFromMemory (s : CPU) (g : SeedWrapperInitMemory s) :
    SegmentAccess initText Crypto.SHA512.rvOps (initEntry s) (initialized s) := by
  obtain ⟨_, saveReplay⟩ := wrapperSaveReplay s g
  obtain ⟨_, argReplay⟩ := wrapperInitArgsReplay s g
  have initCode := g.init.replay saveReplay
  have pcEven : s.pc.toNat % 2 = 0 := by have same := g.alignedPC; omega
  have initPC := ordinary_init_pc s
  have exactCode := initPC.symm ▸ initCode.replay argReplay
  have alignedInit : (initEntry s).pc.toNat % 2 = 0 := by
    rw [initPC, BitVec.toNat_add]
    change (s.pc.toNat + 96) % 2^64 % 2 = 0
    omega
  have alignedIV : (pool (initEntry s)).toNat % 8 = 0 := by
    rw [toInit_iv]
    unfold wrapperIV
    rw [BitVec.toNat_add]
    have align := g.alignedPC
    change (s.pc.toNat + 2968) % 2^64 % 8 = 0
    omega
  have slotWrite : (initEntry s).mem.canWrite (buffer (initEntry s)) 72 = true := by
    rw [toInit_state, toInit_mem, wrapperEntered, (execute_grants (callerEnter 208) s _ 72).1]
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j hj
    exact (allPerm_true_iff _ _ _ _).mp g.frameWrite j (by omega)
  have slotRead : ∀ j < 64,
      (initEntry s).mem.canRead (pool (initEntry s) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    rw [toInit_iv, toInit_mem, wrapperEntered]
    exact (execute_grants (callerEnter 208) s _ 1).2 (g.ivRead j hj)
  have frameRam := g.frameRAM.offset (k := 0) (size := 72) (by decide) (by decide)
  exact seedInit_fromCaller _ ⟨exactCode, alignedInit, (toInit_state s).symm ▸ alignedFrame s g,
    alignedIV, (toInit_state s).symm ▸ (by simpa using frameRam), (toInit_iv s).symm ▸ g.ivRAM,
    slotWrite, slotRead⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem wrapperInitDataFromMemory (s : CPU) (g : SeedWrapperInitMemory s) :
    SeedInitInput (initEntry s) := by
  have enterPC : (wrapperEntered s).pc = s.pc + 28#64 := (caller_enter_execution s 208).2.1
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
  · rw [initEntry, (seedWrapperInit_effect (wrapperEntered s)).1.ra, enterPC,
      BitVec.add_assoc, BitVec.toNat_add]
    change (s.pc.toNat + 38) % 2^64 % 2 = 0
    omega

def seedWrapperInitialization_fromMemory (s : CPU) (g : SeedWrapperInitMemory s) : SeedWrapperInitialization s :=
  ⟨wrapperSaveFromMemory s g, wrapperInitArgsFromMemory s g, wrapperInitLeafFromMemory s g, wrapperInitDataFromMemory s g⟩


open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_byte)
open Crypto.Keccak256 (logical_perm logicalPermission logical_read_one logical_write_one)
open Crypto.Reference (sha512InitialWord)
open Crypto.SHA512CallerRebindImage.RISCV64 (entry init)

abbrev Invocation.memory {base : Addr} (call : Invocation base) :=
  callMemory base call.cpu call.extent

theorem Invocation.spanRAM {base : Addr} (call : Invocation base) (r : Region)
    (valid : r.Valid) (positive : 0 < r.bytes)
    (inScope : ∀ p, r.Contains p → call.memory.scope.protected p) : RAMWindow r.base r.bytes := by
  have first := call.borrowWindow r.base (inScope r.base ⟨by rfl, by omega⟩)
  let last := r.base + BitVec.ofNat 64 (r.bytes - 1)
  have lastRAM := call.borrowWindow last
    (inScope last (caller_region_contains_offset r valid _ (by omega)))
  have endFits : r.base.toNat + r.bytes ≤ 2^64 := valid
  have lastAddress : last.toNat = r.base.toNat + (r.bytes - 1) := by
    unfold last
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show r.bytes - 1 < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  have endRAM := lastRAM.2
  rw [lastAddress] at endRAM
  exact ⟨first.1, by omega⟩

theorem Invocation.spanWrite {base : Addr} (call : Invocation base) (r : Region) (valid : r.Valid)
    (exclusive : ∀ p, r.Contains p → call.memory.scope.exclusive p) :
    call.view.mem.canWrite r.base r.bytes = true := by
  apply (allPerm_true_iff _ _ _ _).mpr
  intro i fit
  let p := r.base + BitVec.ofNat 64 i
  have write := logical_write_one (m := call.cpu.mem) call.caller.memory
    (exclusive p (caller_region_contains_offset r valid i fit))
  simpa using (allPerm_true_iff _ _ _ _).mp write 0 (by decide)

theorem Invocation.codeSlice {base : Addr} (call : Invocation base) (ops : List (Array UInt8))
    (off extent : Nat) (positive : 0 < extent) (fit : off + extent ≤ 3032)
    (length : byteLength ops ≤ extent)
    (bytes : loaded ops (base + BitVec.ofNat 64 off) call.cpu) :
    CallerText ops (base + BitVec.ofNat 64 off) extent call.view := by
  let text := regionSlice call.memory.image off extent
  have textValid := regionSlice_valid _ off extent call.caller.memory.imageValid fit
  refine ⟨bytes, call.imageWindow.offset fit positive, ?_, length⟩
  apply (allPerm_true_iff _ _ _ _).mpr
  intro i hi
  let p := text.base + BitVec.ofNat 64 i
  have image := regionSlice_inside _ _ _ call.caller.memory.imageValid fit p
    (caller_region_contains_offset text textValid i hi)
  change (call.view.mem.perm p).x = true
  rw [show call.view.mem.perm p = _ from logical_perm call.memory call.message call.cpu.mem p,
    logicalPermission, if_pos image]
  rfl


private theorem exactIVByte (i j : Fin 8) :
    (sha512InitialWord i).extractLsb' (8 * j.val) 8 = Crypto.SHA512.RISCV64IV[8 * i.val + j.val]!.toBitVec := by
  revert i j
  decide +kernel

theorem callerIVByte {base : Addr} (call : Invocation base) (k : Fin 64) :
    call.cpu.mem.read8 (base + 2968#64 + BitVec.ofNat 64 k.val) =
      Crypto.SHA512.RISCV64IV[k.val]!.toBitVec := by
  let i : Fin 8 := ⟨k.val / 8, by have := k.isLt; omega⟩
  let j : Fin 8 := ⟨k.val % 8, Nat.mod_lt _ (by decide)⟩
  have pos : 8 * i.val + j.val = k.val := by
    change 8 * (k.val / 8) + k.val % 8 = k.val
    omega
  have address : base + 2968#64 + wordOffset i.val + BitVec.ofNat 64 j.val =
      base + 2968#64 + BitVec.ofNat 64 k.val := by
    unfold wordOffset
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, pos]
  rw [← address, ← read64_byte, call.caller.code.initial i, exactIVByte, pos]


set_option maxRecDepth 8192 in
theorem wrapperInitMemory_fromCaller {base : Addr} (call : Invocation base) :
    SeedWrapperInitMemory call.view := by
  have pc : call.view.pc = base := call.caller.pc
  have frame : wrapperFrame call.view = regionSlice call.memory.frame 864 320 := by
    unfold wrapperFrame regionSlice Crypto.Poly1305.RISCV64.reservedStack
    change (⟨call.cpu.reg 2#5 - 320#64, 320⟩ : Region) =
      ⟨call.cpu.reg 2#5 - 1184#64 + 864#64, 320⟩
    congr 1
    rw [show (1184#64 : Addr) = 320#64 + 864#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have iv : wrapperIV call.view = regionSlice call.memory.image 2968 64 := by
    unfold wrapperIV
    rw [pc]
    rfl
  have frameValid : (wrapperFrame call.view).Valid := frame.symm ▸
    regionSlice_valid _ 864 320 call.caller.memory.frameValid (by change 864 + 320 ≤ 1184; decide)
  have ivValid : (wrapperIV call.view).Valid := iv.symm ▸
    regionSlice_valid _ 2968 64 call.caller.memory.imageValid (by change 2968 + 64 ≤ 3032; decide)
  have frameInside : ∀ p, (wrapperFrame call.view).Contains p → call.memory.frame.Contains p := by
    rw [frame]
    exact regionSlice_inside _ 864 320 call.caller.memory.frameValid (by change 864 + 320 ≤ 1184; decide)
  have ivInside : ∀ p, (wrapperIV call.view).Contains p → call.memory.image.Contains p := by
    rw [iv]
    exact regionSlice_inside _ 2968 64 call.caller.memory.imageValid (by change 2968 + 64 ≤ 3032; decide)
  refine ⟨?_, ?_, pc.symm ▸ call.caller.imageAligned, call.caller.stackAligned, frameValid, ?_, ?_,
    ivValid, ?_, ?_, ?_, ?_⟩
  · rw [pc]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      (call.codeSlice entry 0 88 (by decide) (by decide) (by decide +kernel)
        (by simpa using call.caller.code.entryCode))
  · rw [pc]
    have native : Crypto.SHA512CallerRebindImage.RISCV64.init = initText := by decide +kernel
    exact native ▸ call.codeSlice init 96 82 (by decide) (by decide) (by decide +kernel) call.caller.code.initCode
  · exact call.spanRAM _ frameValid (by change 0 < 320; decide) (fun p inside => .inr (.inr (frameInside p inside)))
  · exact call.spanWrite _ frameValid (fun p inside => .inr (frameInside p inside))
  · rw [iv]
    exact call.imageWindow.offset (k := 2968) (size := 64) (by decide) (by decide)
  · intro j hj
    exact logical_read_one call.caller.memory (.inr (.inr (.inr
      (ivInside _ (caller_region_contains_offset _ ivValid j hj)))))
  · intro k
    unfold wrapperIV
    rw [pc]
    exact callerIVByte call k
  · intro p both
    exact call.caller.memory.frameImage p ⟨frameInside p both.1, ivInside p both.2⟩

def wrapperInitSail_fromCaller {base : Addr} (call : Invocation base) :
    SeedWrapperInitialization call.view :=
  seedWrapperInitialization_fromMemory call.view (wrapperInitMemory_fromCaller call)


end Crypto.SHA512Blocks.RISCV64.Caller
