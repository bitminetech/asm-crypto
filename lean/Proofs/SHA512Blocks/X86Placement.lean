import Proofs.SHA512Blocks.X86Operands
import Proofs.SHA512OneShot.X86CompressionAdmission

namespace Crypto.SHA512Blocks.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.X86_64 (byteView byteView_read byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority caller_enter_execution entered_caller_state callerStack)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots releaseFrame release_step return_run restored_live)
open Crypto.Reference.SHA512Block (Block)
open Crypto.Ed25519.PublicKey.X86_64 (observedDataGrants checkedFragment fragmentPlacement_fromText fragment_keepsText
  compressorFragment popAccesses callerEnter_granted)
open Crypto.SHA512OneShot.X86_64 (loopSetup preparedBlock runBlock runBlock_hash latchAfterCompressor runBlocks runBlocks_zero runBlocks_succ
  runBlocks_frame BlockLoopFrame LoopInputs LoopBlockPlacement LoopPlacement BlockOperand setup_effect
  CompressionAdmission CompressionAccess compressionAdmission)

structure LoopLatchMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  pc : s.rip = base + 1097#64
  text : loaded blockImage base s
  code : CodeAuthority blockImage base auth
  live : s.ms = none
  running : (run blockLoopEndCode s).ms = none
  countRead : ∀ j < 8, canonical (s.regs.get .rsp + 640#64 + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rsp + 640#64 + BitVec.ofNat 64 j)
  countWrite : ∀ j < 8, canonical (s.regs.get .rsp + 640#64 + BitVec.ofNat 64 j) = true ∧
    auth.writable (s.regs.get .rsp + 640#64 + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
theorem loopLatch_fromMemory {base auth s} (entry : LoopLatchMemory base auth s) :
    FragmentPlacement base auth s blockLoopEndCode ∧ loaded blockImage base (run blockLoopEndCode s) := by
  let advanced := advanceSource s
  let dec : Instr := ⟨.un .dec .q (.mem blockCountSlot), 8⟩
  let events : List DataAccess := [⟨false, s.regs.get .rsp + 640#64, 8⟩, ⟨true, s.regs.get .rsp + 640#64, 8⟩]
  have raw : Crypto.BlsFpNeg.X86_64.localAccesses advanced dec = some events := by
    simp [advanced, dec, events, advanceSource, blockCountSlot, Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get_set_ne]
  have grants : observedDataGrants auth blockLoopEndCode s := by
    refine ⟨⟨[], rfl, by simp⟩, ?_⟩
    rw [advanceSource_effect s entry.live]
    refine ⟨⟨events, raw, ?_⟩, ⟨[], rfl, by simp⟩, trivial⟩
    intro a member p hp
    simp only [events, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain ⟨j, fit, addr⟩ := hp
    subst p
    rcases member with rfl | rfl
    · exact entry.countRead j fit
    · exact entry.countWrite j fit
  have access : MachineSeedAccess decodeChunk blockImage base auth s blockLoopEndCode :=
    fragmentPlacement_fromText (off := 1097) (by decide +kernel) entry.pc entry.text entry.code grants entry.running
  exact ⟨compressorFragment access, fragment_keepsText access entry.code entry.text⟩

private theorem prepShape {s : Cpu} (alive : s.ms = none) :
    (preparedBlock s).mem = s.mem ∧ (preparedBlock s).ms = none ∧ (preparedBlock s).rip = s.rip + 2#64 ∧
      (preparedBlock s).regs.get .rsp = s.regs.get .rsp ∧ (preparedBlock s).regs.get .rsi = s.regs.get .rsi ∧
      (preparedBlock s).regs.get .rdi = s.regs.get .rdi := by
  rw [setup_effect s alive]
  refine ⟨rfl, alive, rfl, ?_, ?_, ?_⟩ <;> rw [Regs.get_set_ne _ _ _ _ (by decide)]

structure SHACompressorReturnMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  pc : s.rip = base + 1117#64
  text : loaded blockImage base s
  code : CodeAuthority blockImage base auth
  live : s.ms = none
  link : canonical (s.mem.readSize .q (s.regs.get .rsp + 648#64 + 48#64)) = true
  stack : ∀ j < 56, canonical (s.regs.get .rsp + 648#64 + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rsp + 648#64 + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
theorem seedSHACompressorReturn_fromMemory {base auth s} (entry : SHACompressorReturnMemory base auth s) :
    FragmentPlacement base auth s blockRestoreCode := by
  have grants : observedDataGrants auth blockRestoreCode s := by
    change observedDataGrants auth (returnCode 648#64 7) s
    refine ⟨⟨[], rfl, by simp⟩, ?_⟩
    rw [release_step s 648#64 7 entry.live]
    apply popAccesses (s := releaseFrame s 648#64 7) returnSlots entry.live
      (by intro slot h; simp only [returnSlots, List.mem_cons, List.mem_nil_iff, or_false] at h;
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    intro j fit
    have sp : (releaseFrame s 648#64 7).regs.get .rsp = s.regs.get .rsp + 648#64 := by
      simp only [releaseFrame, Regs.get_set_same]
    rw [sp]
    exact entry.stack j fit
  have live : (run blockRestoreCode s).ms = none :=
    (congrArg Cpu.ms (return_run s 648#64 7 entry.live entry.link)).trans
      ((restored_live s 648#64 7).trans entry.live)
  exact compressorFragment (fragmentPlacement_fromText (off := 1117) (by decide +kernel)
    entry.pc entry.text entry.code grants live)


def owned (s : Cpu) (args : Arguments) :=
  scope (addresses s) args.count (frame s) (code s) (constants s) (link s)

def authority (s : Cpu) (args : Arguments) : Authority where
  readable := (owned s args).protected
  writable := (owned s args).exclusive
  executable := (code s).Contains

structure NativeMemory (s : Cpu) (args : Arguments) : Prop where
  entry : EntryLayout s args
  loaded : loaded blockImage s.rip s
  exactAuthority : ∀ p, (owned s args).protected p → canonical p = true

theorem instructionAuthority {s : Cpu} {args : Arguments} (m : NativeMemory s args) :
    CodeAuthority blockImage s.rip (authority s args) := by
  refine ⟨?_, ?_⟩
  · intro i fit
    have width : Crypto.Keccak256.byteLength blockImage = 1135 := by decide +kernel
    rw [width] at fit
    exact ⟨canonicalOff m.entry i fit, caller_region_contains_offset _ m.entry.geometry.codeValid i fit⟩
  · intro p h
    exact m.entry.geometry.immutable p (.inr (.inr (.inl h)))

private theorem frameRead {s : Cpu} {args : Arguments} (m : NativeMemory s args) (j : Nat) (fit : j < 696) :
    canonical ((frame s).base + BitVec.ofNat 64 j) = true ∧
      (authority s args).readable ((frame s).base + BitVec.ofNat 64 j) := by
  have inside := caller_region_contains_offset _ m.entry.geometry.frameValid j fit
  exact ⟨m.exactAuthority _ (.inr (.inr inside)), .inr (.inr inside)⟩

private theorem frameWrite {s : Cpu} {args : Arguments} (m : NativeMemory s args) (j : Nat) (fit : j < 696) :
    canonical ((frame s).base + BitVec.ofNat 64 j) = true ∧
      (authority s args).writable ((frame s).base + BitVec.ofNat 64 j) := by
  have inside := caller_region_contains_offset _ m.entry.geometry.frameValid j fit
  exact ⟨m.exactAuthority _ (.inr (.inr inside)), .inr inside⟩

theorem siteText {initial s : Cpu} {args : Arguments} {k : Nat} (m : NativeMemory initial args)
    (site : BlockSite initial s k) : loaded blockImage initial.rip s := by
  intro i fit
  let p := initial.rip + BitVec.ofNat 64 i
  have width : Crypto.Keccak256.byteLength blockImage = 1135 := by decide +kernel
  have inCode : (code initial).Contains p :=
    caller_region_contains_offset _ m.entry.geometry.codeValid _ (by rwa [width] at fit)
  have shared : (owned initial args).shared p := .inr (.inr (.inl inCode))
  have away := m.entry.geometry.immutable p shared
  change UInt8.ofBitVec (s.mem.read p) = _
  rw [site.immutable p (fun h => away (.inr h)) (fun h => away (.inl h))]
  exact m.loaded i fit


set_option maxRecDepth 8192 in
private theorem setup_fromSite {initial s : Cpu} {args : Arguments} {i : Fin (argumentBlocks args).length}
    (m : NativeMemory initial args) (site : BlockSite initial s i.val) :
    FragmentPlacement initial.rip (authority initial args) s loopSetup := by
  have rules := instructionAuthority m
  have text := siteText m site
  have prepared := prepShape site.live
  exact
    compressorFragment (fragmentPlacement_fromText (off := 37) (by decide +kernel) site.pc text rules
      ⟨⟨[], rfl, by simp⟩, trivial⟩ prepared.2.1)

set_option maxRecDepth 8192 in
private theorem core_fromSite {initial s : Cpu} {args : Arguments} {i : Fin (argumentBlocks args).length}
    (m : NativeMemory initial args) (site : BlockSite initial s i.val) :
    CompressionAdmission initial.rip (authority initial args) (preparedBlock s) := by
  let t := preparedBlock s
  have rules := instructionAuthority m
  have text := siteText m site
  have prepared := prepShape site.live
  have here : t.rip = initial.rip + 39#64 := by
    rw [show t.rip = _ from prepared.2.2.1, site.pc, BitVec.add_assoc]
    rfl
  have ptr : t.regs.get .rsp = (frame initial).base := prepared.2.2.2.1.trans site.stack
  have ctx : t.regs.get .rdi = (addresses initial).hash := prepared.2.2.2.2.2.trans site.hash
  have op := firstOperand m.entry site
  have access : CompressionAdmission initial.rip (authority initial args) t := by
    refine ⟨⟨here, ?_, rules, op.compressor.input, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro j inside
      change UInt8.ofBitVec (t.mem.read _) = _
      rw [show t.mem = _ from prepared.1]
      exact text j inside
    · intro j fit
      rw [show t.regs.get .rsi = _ from prepared.2.2.2.2.1, site.source, BitVec.add_assoc, ← BitVec.ofNat_add]
      have index : i.val < args.count.toNat := by simpa only [length_args] using i.isLt
      have inside := caller_region_contains_offset _ m.entry.geometry.dataValid _ (by change 128 * i.val + j < 128 * args.count.toNat; omega)
      exact ⟨m.exactAuthority _ (.inl (.inl inside)), .inl (.inl inside)⟩
    · intro j fit
      rw [ptr]
      exact frameWrite m j (by omega)
    · intro j fit
      rw [ptr]
      exact frameRead m j (by omega)
    · intro j fit
      rw [ptr]
      exact frameWrite m j (by omega)
    · intro j fit
      rw [ctx]
      have inside := caller_region_contains_offset _ m.entry.geometry.hashValid j fit
      exact ⟨m.exactAuthority _ (.inr (.inl inside)), .inr (.inl inside)⟩
    · intro j fit
      rw [ctx]
      have inside := caller_region_contains_offset _ m.entry.geometry.hashValid j fit
      exact ⟨m.exactAuthority _ (.inr (.inl inside)), .inl inside⟩
    · intro j fit
      have inside := caller_region_contains_offset _ m.entry.geometry.constantsValid j fit
      exact ⟨m.exactAuthority _ (.inl (.inr (.inr (.inr (.inl inside))))), .inl (.inr (.inr (.inr (.inl inside))))⟩
  exact access

private theorem placedLatch {initial done : Cpu} {args : Arguments} (m : NativeMemory initial args)
    (pc : done.rip = initial.rip + 1097#64) (stack : done.regs.get .rsp = (frame initial).base)
    (live : done.ms = none) (running : (run blockLoopEndCode done).ms = none)
    (text : loaded blockImage initial.rip done) :
    FragmentPlacement initial.rip (authority initial args) done blockLoopEndCode := by
  have tail : LoopLatchMemory initial.rip (authority initial args) done := by
    refine ⟨pc, text, instructionAuthority m, live, running, ?_, ?_⟩
    · intro j fit
      rw [stack, BitVec.add_assoc, ← show BitVec.ofNat 64 640 = 640#64 from rfl, ← BitVec.ofNat_add]
      exact frameRead m _ (by omega)
    · intro j fit
      rw [stack, BitVec.add_assoc, ← show BitVec.ofNat 64 640 = 640#64 from rfl, ← BitVec.ofNat_add]
      exact frameWrite m _ (by omega)
  exact (loopLatch_fromMemory tail).1

private theorem latchReady {s t done : Cpu} (remaining : Val)
    (progress : X86CompressorProgress t done)
    (mem : t.mem = s.mem) (sp : t.regs.get .rsp = s.regs.get .rsp) (pc : t.rip = s.rip + 2#64)
    (separate : ∀ i : Fin 8, 64 ≤ (frameCount t + BitVec.ofNat 64 i.val - hashAddress t).toNat)
    (canonicalPC : canonical s.rip = true)
    (word : s.mem.readSize .q (frameCount s) = remaining + 1#64) :
    (run blockLoopEndCode done).ms = none := by
  have count : t.mem.readSize .q (frameCount t) = remaining + 1#64 := by
    rw [mem, frameCount, sp]
    exact word
  exact (latchAfterCompressor s t done remaining progress pc count separate canonicalPC).live

private theorem latch_fromProgress {initial s t done : Cpu} {args : Arguments}
    (m : NativeMemory initial args) (remaining : Val)
    (sitePC : s.rip = initial.rip + 37#64)
    (siteSP : s.regs.get .rsp = (frame initial).base)
    (progress : X86CompressorProgress t done)
    (movedMem : t.mem = s.mem) (movedSP : t.regs.get .rsp = s.regs.get .rsp) (movedPC : t.rip = s.rip + 2#64)
    (separate : ∀ i : Fin 8, 64 ≤ (frameCount t + BitVec.ofNat 64 i.val - hashAddress t).toNat)
    (canonicalPC : canonical s.rip = true)
    (word : s.mem.readSize .q (frameCount s) = remaining + 1#64)
    (text : loaded blockImage initial.rip done) :
    FragmentPlacement initial.rip (authority initial args) done blockLoopEndCode := by
  have pc : done.rip = initial.rip + 1097#64 := by
    rw [progress.pc, movedPC, sitePC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have sp := progress.stack.trans (movedSP.trans siteSP)
  exact placedLatch m pc sp progress.live
    (latchReady remaining progress movedMem movedSP movedPC separate canonicalPC word) text

private theorem latch_fromSite {initial s : Cpu} {args : Arguments} {i : Fin (argumentBlocks args).length}
    (m : NativeMemory initial args) (site : BlockSite initial s i.val) (remaining : Val)
    (word : s.mem.readSize .q (frameCount s) = remaining + 1#64)
    (text : loaded blockImage initial.rip (compressorDigest (preparedBlock s))) :
    FragmentPlacement initial.rip (authority initial args) (compressorDigest (preparedBlock s)) blockLoopEndCode :=
  let setup := prepShape site.live
  let op := firstOperand m.entry site
  latch_fromProgress m remaining site.pc site.stack (compressorDigest_progress (preparedBlock s) op.compressor)
    setup.1 setup.2.2.2.1 setup.2.2.1 op.countDisjoint op.canonical word text

noncomputable def blockPlacement {initial s : Cpu} {args : Arguments} {i : Fin (argumentBlocks args).length}
    (m : NativeMemory initial args) (site : BlockSite initial s i.val)
    (remaining : Val) (word : s.mem.readSize .q (frameCount s) = remaining + 1#64) :
    LoopBlockPlacement initial.rip (authority initial args) s :=
  let core := compressionAdmission (core_fromSite m site)
  ⟨setup_fromSite m site, core.placement, latch_fromSite m site remaining word core.text⟩

set_option maxRecDepth 8192 in
noncomputable def loopPlacement {initial : Cpu} {args : Arguments} (m : NativeMemory initial args)
    (n k : Nat) (size : k + n = (argumentBlocks args).length)
    (s : Cpu) (site : BlockSite initial s k)
    (count : s.mem.readSize .q (frameCount s) = BitVec.ofNat 64 n) :
    LoopPlacement initial.rip (authority initial args) n s := by
  induction n generalizing k s with
  | zero => exact ()
  | succ n ih =>
    let blocks := argumentBlocks args
    have index : k < blocks.length := by change k + (n + 1) = blocks.length at size; omega
    let i : Fin blocks.length := ⟨k, index⟩
    have sizeNext : k + 1 + n = blocks.length := by
      change k + (n + 1) = blocks.length at size
      omega
    have count' : s.mem.readSize .q (frameCount s) = BitVec.ofNat 64 n + 1#64 := by
      simpa only [Nat.succ_eq_add_one, BitVec.ofNat_add] using count
    have first := blockPlacement (i := i) m site (BitVec.ofNat 64 n) count'
    refine ⟨first, ?_⟩
    by_cases zero : n = 0
    · subst n
      exact ()
    · have nonzero : BitVec.ofNat 64 n ≠ 0#64 := by
        intro h
        have value := congrArg BitVec.toNat h
        have fits : blocks.length < 2 ^ 64 := (length_args args).symm ▸ args.count.isLt
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at value
        exact zero value
      have op := firstOperand (i := i) m.entry site
      have after := runBlock_hash s _ op _ site.live count'
      exact ih (k + 1) sizeNext _ (nextSite m.entry site nonzero after) after.count

private theorem saveOffset (sp : Val) (n : Nat) (within : n ≤ 48) :
    sp - BitVec.ofNat 64 n = sp - 48#64 + BitVec.ofNat 64 (48 - n) := by
  rw [← BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) within]
  calc
    sp - BitVec.ofNat 64 n = sp + (-BitVec.ofNat 64 n) := BitVec.sub_eq_add_neg _ _
    _ = (sp - 48#64 + 48#64) + (-BitVec.ofNat 64 n) := by rw [BitVec.sub_add_cancel]
    _ = (sp - 48#64) + (48#64 - BitVec.ofNat 64 n) := by rw [BitVec.add_assoc, ← BitVec.sub_eq_add_neg]

set_option maxRecDepth 8192 in
private theorem loopExitPC (blocks : List Block) (t : Cpu) (nonempty : blocks ≠ []) (fit : blocks.length < 2^64)
    (ready : LoopInputs blocks t) (live : t.ms = none) (count : t.mem.readSize .q (frameCount t) = BitVec.ofNat 64 blocks.length) :
    (runBlocks blocks.length t).rip = t.rip + 1078#64 := by
  induction blocks generalizing t with
  | nil => exact False.elim (nonempty rfl)
  | cons block rest ih =>
    obtain ⟨first, tail⟩ := ready
    have counter : t.mem.readSize .q (frameCount t) = BitVec.ofNat 64 rest.length + 1#64 := by
      simpa only [List.length_cons, BitVec.ofNat_add] using count
    have step := runBlock_hash t block first (BitVec.ofNat 64 rest.length) live counter
    rw [List.length_cons, runBlocks_succ]
    by_cases stop : rest = []
    · subst rest
      rw [List.length_nil, runBlocks_zero, step.cursor]
      rfl
    · have nonzero : BitVec.ofNat 64 rest.length ≠ 0#64 := by
        intro zero
        have n := congrArg BitVec.toNat zero
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [List.length_cons] at fit; omega)] at n
        exact stop (List.length_eq_zero_iff.mp n)
      rw [ih _ stop (by simp only [List.length_cons] at fit; omega) tail step.live step.count,
        step.cursor, if_neg nonzero, BitVec.add_zero]

private theorem singleRead {s : Cpu} {auth : Authority} {i : Instr} {p : Val}
    (shape : Crypto.BlsFpNeg.X86_64.localAccesses s i = some [⟨false, p, 8⟩])
    (rights : ∀ j < 8, canonical (p + BitVec.ofNat 64 j) = true ∧ auth.readable (p + BitVec.ofNat 64 j)) :
    observedDataGrants auth [i] s := by
  refine ⟨⟨[⟨false, p, 8⟩], shape, ?_⟩, trivial⟩
  intro a here q within
  rw [List.mem_singleton] at here
  subst a
  obtain ⟨j, fit, rfl⟩ := within
  exact rights j fit

private theorem singleWrite {s : Cpu} {auth : Authority} {i : Instr} {p : Val}
    (shape : Crypto.BlsFpNeg.X86_64.localAccesses s i = some [⟨true, p, 8⟩])
    (rights : ∀ j < 8, canonical (p + BitVec.ofNat 64 j) = true ∧ auth.writable (p + BitVec.ofNat 64 j)) :
    observedDataGrants auth [i] s := by
  refine ⟨⟨[⟨true, p, 8⟩], shape, ?_⟩, trivial⟩
  intro a here q within
  rw [List.mem_singleton] at here
  subst a
  obtain ⟨j, fit, rfl⟩ := within
  exact rights j fit

private theorem x86StatusPC (s : Cpu) (alive : s.ms = none) : (step statusWrite s).rip = s.rip + 2#64 := by
  simp [statusWrite, step, Cpu.stopped, alive, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setRip, Cpu.setFlags]

private structure NativeFront (s : Cpu) (args : Arguments) where
  save : FragmentPlacement s.rip (authority s args) s blockEnterCode
  count : FragmentPlacement s.rip (authority s args) (blockSaved s) [countLoad]
  guard : FragmentPlacement s.rip (authority s args) (counted s) blockGateCode
  spill : (argumentBlocks args).length ≠ 0 → FragmentPlacement s.rip (authority s args) (gated s) spillCount

set_option maxRecDepth 8192 in
private theorem nativeSave_checked : checkedFragment decodeChunk blockImage 0 blockEnterCode = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem nativeSaveGrants {s : Cpu} {args : Arguments} (m : NativeMemory s args) :
    observedDataGrants (authority s args) blockEnterCode s := by
  have slot (i : Nat) (fit : i < 6) (p : Val)
      (byte : Crypto.X86_64.DataByte ⟨true, s.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)), 8⟩ p) :
      canonical p = true ∧ (authority s args).writable p := by
    obtain ⟨j, small, whereByte⟩ := byte
    change j < 8 at small
    change p = s.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)) + BitVec.ofNat 64 j at whereByte
    let n := 8 * (i + 1)
    have shift : s.regs.get .rsp - 48#64 = (frame s).base + 648#64 := callerSavedBase s
    have location : p = (frame s).base + BitVec.ofNat 64 (648 + (48 - n + j)) := by
      calc
        p = s.regs.get .rsp - BitVec.ofNat 64 n + BitVec.ofNat 64 j := whereByte
        _ = (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (48 - n)) + BitVec.ofNat 64 j := by
          rw [saveOffset _ n (by dsimp [n]; omega)]
        _ = (frame s).base + BitVec.ofNat 64 (648 + (48 - n + j)) := by
          rw [shift, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
            ← show BitVec.ofNat 64 648 = 648#64 from rfl, ← BitVec.ofNat_add]
    have allowed := frameWrite m (648 + (48 - n + j)) (by dsimp [n]; omega)
    exact location ▸ allowed
  exact callerEnter_granted (s := s) (auth := authority s args) 648#64 7 m.entry.live slot

private theorem nativeSaveLive (s : Cpu) (alive : s.ms = none) : (blockSaved s).ms = none := by
  have saved : blockSaved s = _ := caller_enter_execution s 648#64 7 alive
  exact (congrArg Cpu.ms saved).trans ((entered_caller_state s 648#64 7).1.trans alive)

set_option maxRecDepth 8192 in
private theorem nativeSave {s : Cpu} {args : Arguments} (m : NativeMemory s args) :
    MachineSeedAccess decodeChunk blockImage s.rip (authority s args) s blockEnterCode :=
  fragmentPlacement_fromText nativeSave_checked (BitVec.add_zero _).symm m.loaded
    (instructionAuthority m) (nativeSaveGrants m) (nativeSaveLive s m.entry.live)

set_option maxRecDepth 8192 in
private theorem nativeCount {s : Cpu} {args : Arguments} (m : NativeMemory s args) :
    MachineSeedAccess decodeChunk blockImage s.rip (authority s args) (blockSaved s) [countLoad] := by
  let saved := blockSaved s
  have native := entryCompression m.entry
  have rules := instructionAuthority m
  have saveView := caller_enter_execution s 648#64 7 native.live
  have saveState := entered_caller_state s 648#64 7
  have saveLive : saved.ms = none := by rw [show saved = _ from saveView, saveState.1]; exact native.live
  have savePC : saved.rip = s.rip + 17#64 := by rw [show saved = _ from saveView, saveState.2.1]; rfl
  have saveText := fragment_keepsText (nativeSave m) rules m.loaded
  have pointer : saved.regs.get .rdx = s.regs.get .rdx := by
    rw [show saved = _ from saveView, saveState.2.2.1, Regs.get_set_ne _ _ _ _ (by decide)]
  have countRights (j : Nat) (fit : j < 8) :
      canonical (s.regs.get .rdx + BitVec.ofNat 64 j) = true ∧
      (authority s args).readable (s.regs.get .rdx + BitVec.ofNat 64 j) := by
    have inside := caller_region_contains_offset _ m.entry.geometry.countValid j fit
    exact ⟨m.exactAuthority _ (.inl (.inr (.inl inside))), .inl (.inr (.inl inside))⟩
  have countForm : Crypto.BlsFpNeg.X86_64.localAccesses saved countLoad =
      some [⟨false, s.regs.get .rdx, 8⟩] := by
    simp [countLoad, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, pointer]
  have loadView := counted_view s native.live native.countAway
  have loadLive : (counted s).ms = none := by
    rw [loadView]
    exact saveLive
  have load : MachineSeedAccess decodeChunk blockImage s.rip (authority s args) saved [countLoad] :=
    fragmentPlacement_fromText (off := 17) (by decide +kernel) savePC saveText rules
      (singleRead countForm countRights) loadLive
  exact load

private theorem countedPC {s : Cpu} {args : Arguments} (m : NativeMemory s args) :
    (counted s).rip = s.rip + 20#64 := by
  have native := entryCompression m.entry
  have saveView := caller_enter_execution s 648#64 7 native.live
  have saveState := entered_caller_state s 648#64 7
  rw [counted_view s native.live native.countAway, show (blockSaved s).rip = s.rip + 17#64 from
    (congrArg Cpu.rip saveView).trans saveState.2.1, BitVec.add_assoc]
  rfl

private theorem countedLive {s : Cpu} {args : Arguments} (m : NativeMemory s args) : (counted s).ms = none := by
  have native := entryCompression m.entry
  rw [counted_view s native.live native.countAway]
  change (blockSaved s).ms = none
  rw [show blockSaved s = _ from caller_enter_execution s 648#64 7 native.live,
    (entered_caller_state s 648#64 7).1]
  exact native.live

private theorem countedWord {s : Cpu} {args : Arguments} (m : NativeMemory s args) :
    (counted s).regs.get .rdx = s.mem.readSize .q (s.regs.get .rdx) := by
  have native := entryCompression m.entry
  rw [counted_view s native.live native.countAway]
  change ((blockSaved s).regs.set .rdx _).get .rdx = _
  simp only [Regs.get_set_same]

set_option maxRecDepth 8192 in
private theorem nativeGuard {s : Cpu} {args : Arguments} (m : NativeMemory s args) :
    MachineSeedAccess decodeChunk blockImage s.rip (authority s args) (counted s) blockGateCode := by
  have native := entryCompression m.entry
  have rules := instructionAuthority m
  have loadText : loaded blockImage s.rip (counted s) :=
    fragment_keepsText (nativeCount m) rules (fragment_keepsText (nativeSave m) rules m.loaded)
  have loadLive := countedLive m
  have countPC := countedPC m
  have value := countedWord m
  have guardView := Crypto.SHA512OneShot.X86_64.blockGate_effect (counted s) loadLive (fun zero => by
    rw [countPC, BitVec.add_assoc]
    exact native.skip (value.symm.trans zero))
  have guard : MachineSeedAccess decodeChunk blockImage s.rip (authority s args) (counted s) blockGateCode :=
    fragmentPlacement_fromText (off := 20) (by decide +kernel) countPC loadText rules
      ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ guardView.live
  exact guard

set_option maxRecDepth 8192 in
private theorem nativeSpill {s : Cpu} {args : Arguments} (m : NativeMemory s args) :
    (argumentBlocks args).length ≠ 0 → FragmentPlacement s.rip (authority s args) (gated s) spillCount := by
  let blocks := argumentBlocks args
  let passed := gated s
  have native := entryCompression m.entry
  have rules := instructionAuthority m
  have loadView := counted_view s native.live native.countAway
  have saveView := caller_enter_execution s 648#64 7 native.live
  have saveState := entered_caller_state s 648#64 7
  have loadLive := countedLive m
  have countPC := countedPC m
  have value := countedWord m
  have guardView := Crypto.SHA512OneShot.X86_64.blockGate_effect (counted s) loadLive (fun zero => by
    rw [countPC, BitVec.add_assoc]
    exact native.skip (value.symm.trans zero))
  have guardText : loaded blockImage s.rip passed :=
    fragment_keepsText (nativeGuard m) rules
      (fragment_keepsText (nativeCount m) rules (fragment_keepsText (nativeSave m) rules m.loaded))
  have spillPlacement (notZero : blocks.length ≠ 0) : FragmentPlacement s.rip (authority s args) passed spillCount := by
    have active : (counted s).regs.get .rdx ≠ 0#64 := by
      intro zero
      have n := congrArg BitVec.toNat (native.value.symm.trans (value.symm.trans zero))
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt native.fits] at n
      exact notZero n
    have gatePC : passed.rip = s.rip + 29#64 := by
      rw [show passed.rip = _ from guardView.cursor, if_neg active, countPC, BitVec.add_assoc]
      rfl
    have sp : passed.regs.get .rsp = (frame s).base := by
      rw [show passed.regs = _ from guardView.registers, loadView]
      change ((blockSaved s).regs.set .rdx _).get .rsp = _
      rw [Regs.get_set_ne _ _ _ _ (by decide), show blockSaved s = _ from saveView, saveState.2.2.1, Regs.get_set_same]
      rfl
    have grants : observedDataGrants (authority s args) spillCount passed := by
      apply singleWrite (p := passed.regs.get .rsp + 640#64)
      · simp [spillCount, blockSetupCode, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
          Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
          Crypto.X86_64.operandAccess, blockCountSlot, Ea.addr, Ea.offset]
      · intro j fit
        rw [sp, BitVec.add_assoc, ← show BitVec.ofNat 64 640 = 640#64 from rfl, ← BitVec.ofNat_add]
        exact frameWrite m _ (by omega)
    exact compressorFragment (fragmentPlacement_fromText (off := 29) (by decide +kernel)
      gatePC guardText rules grants ((congrArg Cpu.ms (spill_effect passed guardView.live)).trans guardView.live))
  exact spillPlacement

private def nativeFront {s : Cpu} {args : Arguments} (m : NativeMemory s args) : NativeFront s args :=
  ⟨compressorFragment (nativeSave m), compressorFragment (nativeCount m), compressorFragment (nativeGuard m), nativeSpill m⟩

private structure NativeTail (s : Cpu) (args : Arguments) where
  status : FragmentPlacement s.rip (authority s args) (computed (argumentBlocks args).length s) [statusWrite]
  ret : FragmentPlacement s.rip (authority s args) (positioned (argumentBlocks args).length s) blockRestoreCode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private noncomputable def nativeTail {s : Cpu} {args : Arguments} (m : NativeMemory s args) :
    NativeTail s args := by
  let blocks := argumentBlocks args
  let begin := start blocks.length s
  let finish := computed blocks.length s
  let stop := positioned blocks.length s
  have native := inputFromEntry m.entry
  have rules := instructionAuthority m
  have initial := compressorStart s blocks native.toCompressorEntry
  have loop : BlockLoopFrame begin finish := by
    by_cases empty : blocks = []
    · have zero : blocks.length = 0 := List.length_eq_zero_iff.mpr empty
      have same : finish = begin := by
        change runBlocks blocks.length begin = begin
        rw [zero, runBlocks_zero]
      rw [same]
      exact ⟨rfl, rfl, initial.live, fun _ _ _ => rfl⟩
    · exact runBlocks_frame blocks begin native.ready initial.live (initial.count empty)
  have finishPC : finish.rip = s.rip + 1115#64 := by
    by_cases empty : blocks = []
    · have same : finish = begin := by
        change runBlocks blocks.length begin = begin
        rw [List.length_eq_zero_iff.mpr empty, runBlocks_zero]
      exact (congrArg Cpu.rip same).trans (initial.cursor.trans (by rw [if_pos empty]))
    · have exit := loopExitPC blocks begin empty native.fits native.ready initial.live (initial.count empty)
      exact exit.trans (by rw [show begin.rip = _ from initial.cursor, if_neg empty, BitVec.add_assoc]; rfl)
  have stack : finish.regs.get .rsp = (frame s).base := loop.stack.trans initial.stack
  have preserve (p : Val) (shared : (owned s args).shared p) : finish.mem.read p = s.mem.read p := by
    have away := m.entry.geometry.immutable p shared
    have frameApart := caller_outside_delta _ m.entry.geometry.frameValid p (fun h => away (.inr h))
    have hashApart := caller_outside_delta _ m.entry.geometry.hashValid p (fun h => away (.inl h))
    have cell := loop.outside p (by rw [show begin.regs.get .rsp = _ from initial.stack]; exact (by decide : 648 ≤ 696).trans frameApart)
      (by rw [show hashAddress begin = _ from initial.context]; exact hashApart)
    have same := read8_of_cell p cell
    rw [byteView_read, byteView_read] at same
    exact same.trans (initial.outside p frameApart)
  have finishText : loaded blockImage s.rip finish := by
    intro j fit
    have width : Crypto.Keccak256.byteLength blockImage = 1135 := by decide +kernel
    have inside : (code s).Contains (s.rip + BitVec.ofNat 64 j) :=
      caller_region_contains_offset _ m.entry.geometry.codeValid j (by rwa [width] at fit)
    change UInt8.ofBitVec (finish.mem.read (s.rip + BitVec.ofNat 64 j)) = _
    exact (congrArg UInt8.ofBitVec (preserve _ (.inr (.inr (.inl inside))))).trans (m.loaded j fit)
  have status := statusWrite_effect finish loop.live
  have reset : MachineSeedAccess decodeChunk blockImage s.rip (authority s args) finish [statusWrite] :=
    fragmentPlacement_fromText (off := 1115) (by decide +kernel) finishPC finishText rules
      ⟨⟨[], rfl, by simp⟩, trivial⟩ status.2.2.2
  have resetPC : stop.rip = s.rip + 1117#64 := by
    rw [show stop.rip = _ from x86StatusPC finish loop.live, finishPC, BitVec.add_assoc]
    rfl
  have addr : (frame s).base + 648#64 + 48#64 = s.regs.get .rsp := by
    change callerStack s 648#64 + 648#64 + 48#64 = _
    rw [← callerSavedBase, Crypto.HMACSHA256.X86_64.savedBase, BitVec.sub_add_cancel]
  have linkAddress : stop.regs.get .rsp + 648#64 + 48#64 = s.regs.get .rsp := by
    rw [show stop.regs.get .rsp = _ from status.2.2.1, stack, addr]
  have returnWord : stop.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [show stop.mem = _ from status.2.1, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    have inLink := caller_region_contains_offset _ m.entry.geometry.linkValid j.val j.isLt
    exact congrArg (fun byte => some (none, byte)) (preserve _ (.inr (.inr (.inr (.inr inLink)))))
  have retReady : SHACompressorReturnMemory s.rip (authority s args) stop := by
    refine ⟨resetPC, fragment_keepsText reset rules finishText, rules, status.2.2.2, ?_, ?_⟩
    · rw [linkAddress, returnWord]
      exact native.returnCanonical
    · intro j fit
      rw [show stop.regs.get .rsp = _ from status.2.2.1, stack]
      by_cases low : j < 48
      · rw [BitVec.add_assoc, ← show BitVec.ofNat 64 648 = 648#64 from rfl, ← BitVec.ofNat_add]
        exact frameRead m _ (by omega)
      · have eq : (frame s).base + 648#64 + BitVec.ofNat 64 j =
            s.regs.get .rsp + BitVec.ofNat 64 (j - 48) := by
          rw [← addr, BitVec.add_assoc ((frame s).base + 648#64),
            ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega)]
        rw [eq]
        have inside := caller_region_contains_offset _ m.entry.geometry.linkValid (j - 48) (by change j - 48 < 8; omega)
        exact ⟨m.exactAuthority _ (.inl (.inr (.inr (.inr (.inr inside))))), .inl (.inr (.inr (.inr (.inr inside))))⟩
  exact ⟨compressorFragment reset, seedSHACompressorReturn_fromMemory retReady⟩

noncomputable def nativePlacement {s : Cpu} {args : Arguments} (m : NativeMemory s args) :
    CompressorPlacement s.rip (authority s args) (argumentBlocks args).length s := by
  let blocks := argumentBlocks args
  let begin := start blocks.length s
  let entered := nativeFront m
  let ended := nativeTail m
  have initial := compressorStart s blocks (entryCompression m.entry)
  have body : LoopPlacement s.rip (authority s args) blocks.length begin := by
    by_cases empty : blocks = []
    · have zero : blocks.length = 0 := List.length_eq_zero_iff.mpr empty
      rw [zero]
      exact ()
    · exact loopPlacement m blocks.length 0 (Nat.zero_add _) begin (firstSite m.entry empty) (initial.count empty)
  exact ⟨entered.save, entered.count, entered.guard, entered.spill, body, ended.status, ended.ret⟩

end Crypto.SHA512Blocks.X86_64
