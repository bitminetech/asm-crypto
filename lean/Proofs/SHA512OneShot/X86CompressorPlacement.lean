import Proofs.SHA512OneShot.X86CallerLoopPlacement
import Proofs.SHA512OneShot.X86CallerBlocks
import Proofs.Ed25519PublicKey.X86SHACompressorEpilogue

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.Reference.SHA512Block (Block)
open Crypto.Reference.SHA512Digest (messageBlocks)
open Crypto.Poly1305.X86_64 (CodeAuthority callerStack caller_enter_execution entered_caller_state)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.SHA512Block.X86_64
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Ed25519.PublicKey.X86_64 (fragmentPlacement_fromText fragment_keepsText compressorFragment
  observedDataGrants callerEnter_granted SHACompressorReturnMemory seedSHACompressorReturn_fromMemory)

private theorem saveOffset (sp : Val) (n : Nat) (within : n ≤ 48) :
    sp - BitVec.ofNat 64 n = sp - 48#64 + BitVec.ofNat 64 (48 - n) := by
  rw [← BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) within]
  calc
    sp - BitVec.ofNat 64 n = sp + (-BitVec.ofNat 64 n) := BitVec.sub_eq_add_neg _ _
    _ = (sp - 48#64 + 48#64) + (-BitVec.ofNat 64 n) := by rw [BitVec.sub_add_cancel]
    _ = (sp - 48#64) + (48#64 - BitVec.ofNat 64 n) := by rw [BitVec.add_assoc, ← BitVec.sub_eq_add_neg]

private structure CompressorPrologue (base : Val) (auth : Authority) (s : Cpu) where
  save : FragmentPlacement base auth s blockEnterCode
  guard : FragmentPlacement base auth (blockSaved s) blockGateCode
  spill : FragmentPlacement base auth (blockPassed s) spillCount

set_option maxRecDepth 8192 in
private theorem compressorPrologue {base auth s} {blocks : List Block} (ready : CompressorInput s blocks)
    (present : blocks ≠ []) (pc : s.rip = base) (code : CodeAuthority blockImage base auth)
    (text : loaded blockImage base s)
    (save : ∀ j < 48, canonical (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) = true ∧
      auth.writable (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 j))
    (count : ∀ j < 8, canonical (s.regs.get .rsp - 56#64 + BitVec.ofNat 64 j) = true ∧
      auth.writable (s.regs.get .rsp - 56#64 + BitVec.ofNat 64 j)) : Nonempty (CompressorPrologue base auth s) := by
  let saved := blockSaved s
  let gated := blockPassed s
  have saveView := caller_enter_execution s 648#64 7 ready.live
  have frame := entered_caller_state s 648#64 7
  have saveLive : saved.ms = none := by rw [show saved = _ from saveView, frame.1]; exact ready.live
  have savePC : saved.rip = base + 17#64 := by rw [show saved = _ from saveView, frame.2.1, pc]; rfl
  have saveData := callerEnter_granted 648#64 7 ready.live (fun i fit p ⟨j, small, _⟩ => by
    change j < 8 at small
    subst p
    change canonical (s.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)) + BitVec.ofNat 64 j) = true ∧ _
    rw [saveOffset _ _ (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact save _ (by omega))
  have first : MachineSeedAccess decodeChunk blockImage base auth s blockEnterCode := fragmentPlacement_fromText (off := 0)
    (by decide +kernel) (by simpa using pc) text code saveData saveLive
  have saveText := fragment_keepsText first code text
  have regCount : saved.regs.get .rdx = s.regs.get .rdx := by
    rw [show saved = _ from saveView, frame.2.2.1, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdx)]
  have positive : saved.regs.get .rdx ≠ 0#64 := by
    intro zero
    have n := congrArg BitVec.toNat ((regCount.trans ready.value).symm.trans zero)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ready.fits] at n
    exact present (List.length_eq_zero_iff.mp n)
  have guard := blockGate_effect saved saveLive (fun zero => False.elim (positive zero))
  have second : MachineSeedAccess decodeChunk blockImage base auth saved blockGateCode := fragmentPlacement_fromText (off := 17)
    (by decide +kernel) savePC saveText code ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ guard.live
  have gateText := fragment_keepsText second code saveText
  have gatePC : gated.rip = base + 26#64 := by
    rw [show gated.rip = _ from guard.cursor, if_neg positive, savePC, BitVec.add_assoc]
    rfl
  have slot : gated.regs.get .rsp + 640#64 = s.regs.get .rsp - 56#64 := by
    rw [show gated.regs = _ from guard.registers, show saved = _ from saveView, frame.2.2.1, Regs.get_set_same,
      callerStack, BitVec.sub_sub]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have grants : observedDataGrants auth spillCount gated := by
    refine ⟨⟨[⟨true, gated.regs.get .rsp + 640#64, 8⟩], ?_, ?_⟩, trivial⟩
    · simp [spillCount, blockSetupCode, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
        blockCountSlot, Ea.addr, Ea.offset]
    · intro a aa p byte
      rw [List.mem_singleton] at aa
      subst a
      obtain ⟨j, fit, _⟩ := byte
      subst p
      change canonical (gated.regs.get .rsp + 640#64 + BitVec.ofNat 64 j) = true ∧ auth.writable _
      rw [slot]
      exact count j fit
  have third : MachineSeedAccess decodeChunk blockImage base auth gated spillCount :=
    fragmentPlacement_fromText (off := 26) (by decide +kernel) gatePC gateText code grants
      ((congrArg Cpu.ms (spill_effect gated guard.live)).trans guard.live)
  exact ⟨⟨compressorFragment first, compressorFragment second, compressorFragment third⟩⟩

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

set_option maxRecDepth 8192 in
private theorem loopExitLink (s : Cpu) (blocks : List Block) (ready : CompressorInput s blocks)
    (present : blocks ≠ []) :
    let out := compressorEnd blocks.length s
    out.regs.get .rsp = callerStack s 648#64 ∧
      canonical (out.mem.readSize .q (out.regs.get .rsp + 648#64 + 48#64)) = true := by
  let start := blockStart blocks.length s
  let out := compressorEnd blocks.length s
  have begin := compressorStart s blocks ready
  have end_ := runBlocks_frame blocks start ready.ready begin.live (begin.count present)
  have sp : out.regs.get .rsp = callerStack s 648#64 := end_.stack.trans begin.stack
  have saved : callerStack s 648#64 + 648#64 + 48#64 = s.regs.get .rsp := by
    rw [BitVec.add_assoc (callerStack s 648#64), callerStack, BitVec.sub_sub,
      show 648#64 + 48#64 = 48#64 + 648#64 from rfl, BitVec.sub_add_cancel]
  have word : out.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    let p := s.regs.get .rsp + BitVec.ofNat 64 j.val
    have early : 696 ≤ (p - callerStack s 648#64).toNat := by
      have position : s.regs.get .rsp = callerStack s 648#64 + 696#64 := saved.symm.trans (by rw [BitVec.add_assoc]; rfl)
      have hz : p = callerStack s 648#64 + 696#64 + BitVec.ofNat 64 j.val :=
        congrArg (fun p : Val => p + BitVec.ofNat 64 j.val) position
      rw [hz, BitVec.add_assoc, BitVec.add_comm (callerStack s 648#64), BitVec.add_sub_cancel]
      exact (show ∀ j : Fin 8, 696 ≤ (696#64 + BitVec.ofNat 64 j.val).toNat by decide +kernel) j
    have late := end_.outside p (by rw [show start.regs.get .rsp = _ from begin.stack]; exact (show 648 ≤ 696 by decide).trans early)
      (by rw [show hashAddress start = _ from begin.context]; exact ready.linkAway j)
    exact late.trans (congrArg (fun v => some (none, v)) (begin.outside p early))
  exact ⟨sp, by rw [sp, saved, word]; exact ready.returnCanonical⟩

set_option maxRecDepth 8192 in
noncomputable def streamCompressorPlacement {base s m extent auth} (call : CallerEntry base s m extent auth)
    (present : messageBlocks m.bytes.data ≠ [])
    (text : loaded blockImage (base + 672#64) (enterFullCall (callerBlockFront s))) :
    CompressorPlacement (base + 672#64) (logicalAuthority base s m extent) (messageBlocks m.bytes.data).length
      (enterFullCall (callerBlockFront s)) := by
  let t := enterFullCall (callerBlockFront s)
  let blocks := messageBlocks m.bytes.data
  let start := callerBlockStart s m
  let stop := compressorEnd blocks.length t
  have site := callerCompressorSite call present
  have ready := callerCompressorInput call present
  have first := callerBlockStart_site call present
  have code := codeAuthority call blockImage 672 (by decide +kernel)
  have save : ∀ j < 48, canonical (t.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) = true ∧
      (logicalAuthority base s m extent).writable (t.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) := by
    intro j fit
    rw [site.stack, BitVec.sub_sub]
    exact frameByte_write call 384 j (by decide) (by omega)
  have spill : ∀ j < 8, canonical (t.regs.get .rsp - 56#64 + BitVec.ofNat 64 j) = true ∧
      (logicalAuthority base s m extent).writable (t.regs.get .rsp - 56#64 + BitVec.ofNat 64 j) := by
    intro j fit
    rw [site.stack, BitVec.sub_sub]
    exact frameByte_write call 392 j (by decide) (by omega)
  let prologue := Classical.choice (compressorPrologue ready present site.pc code text save spill)
  let body := callerLoopPlacement call present
  have exit := loopExitLink t blocks ready present
  have pos : stop.rip = base + 672#64 + 1112#64 := by
    change (runBlocks blocks.length start).rip = _
    rw [loopExitPC blocks start present ready.fits ready.ready first.live first.count,
      show start.rip = _ from first.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have loop := runBlocks_frame blocks start ready.ready first.live first.count
  have hashAddr : hashAddress start = s.regs.get .rsp - 1032#64 + 768#64 := by
    rw [show hashAddress start = _ from first.hash]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have endText : loaded blockImage (base + 672#64) stop := by
    intro j inside
    let p := base + 672#64 + BitVec.ofNat 64 j
    have codeHere := code.code j inside
    have frameOut : 1032 ≤ (p - (s.regs.get .rsp - 1032#64)).toNat := by
      apply call.memory.frame_outside
      right
      right
      change (callMemory base s extent).image.Contains p
      unfold p
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 672 = 672#64 from rfl, ← BitVec.ofNat_add]
      have width : Crypto.Keccak256.byteLength blockImage + 672 ≤ 2512 := by decide +kernel
      exact Crypto.ARM64.Imported.caller_region_contains_offset _ call.memory.imageValid _
        (by change 672 + j < 2512; omega)
    have same := loop.outside p (by rw [show start.regs.get .rsp = _ from first.stack]; exact (show 648 ≤ 1032 by decide).trans frameOut)
      (by rw [hashAddr]; exact frameOffset p _ 768 1032 64 (by decide) (by decide) frameOut)
    have held := Crypto.ARM64.Imported.read8_of_cell p same
    rw [Crypto.X86_64.byteView_read, Crypto.X86_64.byteView_read] at held
    change UInt8.ofBitVec (stop.mem.read p) = _
    rw [show stop.mem.read p = start.mem.read p from held, first.outside p frameOut]
    exact call.image.compress j inside
  have rest : SHACompressorReturnMemory (base + 672#64) (logicalAuthority base s m extent) stop := by
    refine ⟨pos, endText, code, loop.live, exit.2, ?_⟩
    intro j fit
    have where_ : stop.regs.get .rsp + 648#64 = s.regs.get .rsp - 384#64 := by
      rw [show stop.regs.get .rsp = _ from loop.stack, show start.regs.get .rsp = _ from first.stack]
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [where_]
    exact frameByte_read call 384 j (by decide) (by omega)
  exact ⟨prologue.save, prologue.guard, fun _ => prologue.spill, body, seedSHACompressorReturn_fromMemory rest⟩

set_option maxRecDepth 8192 in
noncomputable def frameOneBlockPlacement {base s m extent auth t} (call : CallerEntry base s m extent auth)
    (block : Block) (ready : CompressorInput t [block]) (pc : t.rip = base + 672#64)
    (stack : t.regs.get .rsp = s.regs.get .rsp - 336#64)
    (hash : hashAddress t = s.regs.get .rsp - 264#64) (source : t.regs.get .rsi = s.regs.get .rsp - 192#64)
    (text : loaded blockImage (base + 672#64) t) :
    CompressorPlacement (base + 672#64) (logicalAuthority base s m extent) 1 t := by
  let start := blockStart 1 t
  let stop := compressorEnd 1 t
  have present : [block] ≠ [] := by simp
  have code := codeAuthority call blockImage 672 (by decide +kernel)
  have save (j : Nat) (fit : j < 48) :
      canonical (t.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) = true ∧
        (logicalAuthority base s m extent).writable (t.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) := by
    rw [stack, BitVec.sub_sub]
    exact frameByte_write call 384 j (by decide) (by omega)
  have spill (j : Nat) (fit : j < 8) :
      canonical (t.regs.get .rsp - 56#64 + BitVec.ofNat 64 j) = true ∧
        (logicalAuthority base s m extent).writable (t.regs.get .rsp - 56#64 + BitVec.ofNat 64 j) := by
    rw [stack, BitVec.sub_sub]
    exact frameByte_write call 392 j (by decide) (by omega)
  let prologue := Classical.choice (compressorPrologue ready present pc code text save spill)
  have first := oneBlockStart t ready.live ready.value
  have root : Crypto.Poly1305.X86_64.callerStack t 648#64 = s.regs.get .rsp - 1032#64 := by
    rw [callerStack, stack, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have firstPC : start.rip = base + 706#64 := by rw [show start.rip = _ from first.pc, pc, BitVec.add_assoc]; rfl
  have sequence : BlockResult start (runBlock start) block 0#64 :=
    runBlock_hash start block ready.ready.1 0#64 first.live first.count
  have imageByte (j : Nat) (inside : j < Crypto.Keccak256.byteLength blockImage) :
      1032 ≤ (base + 672#64 + BitVec.ofNat 64 j - (s.regs.get .rsp - 1032#64)).toNat := by
    apply call.memory.frame_outside
    right
    right
    change (callMemory base s extent).image.Contains (base + 672#64 + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 672 = 672#64 from rfl, ← BitVec.ofNat_add]
    have width : Crypto.Keccak256.byteLength blockImage + 672 ≤ 2512 := by decide +kernel
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ call.memory.imageValid _
      (by change 672 + j < 2512; omega)
  have startText : loaded blockImage (base + 672#64) start := by
    intro j fit
    have unchanged := first.outside (base + 672#64 + BitVec.ofNat 64 j)
      (by rw [root]; exact (show 696 ≤ 1032 by decide).trans (imageByte j fit))
    change UInt8.ofBitVec (start.mem.read _) = _
    rw [unchanged]
    exact text j fit
  have read (j : Nat) (fit : j < 128) : canonical (start.regs.get .rsi + BitVec.ofNat 64 j) = true ∧
      (logicalAuthority base s m extent).readable (start.regs.get .rsi + BitVec.ofNat 64 j) := by
    rw [show start.regs.get .rsi = _ from first.source, source]
    exact frameByte_read call 192 j (by decide) (by omega)
  let one := blockPlacement call ready.ready.1 0#64 first.count firstPC first.live
    (first.stack.trans root) (first.context.trans hash) startText read
  have endPC : stop.rip = base + 672#64 + 1112#64 := by
    change (runBlock start).rip = _
    rw [sequence.cursor, if_pos rfl, firstPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have frames : stop.regs.get .rsp = s.regs.get .rsp - 1032#64 := sequence.stack.trans (first.stack.trans root)
  have endText : loaded blockImage (base + 672#64) stop := by
    intro j fit
    let p := base + 672#64 + BitVec.ofNat 64 j
    have ctx : hashAddress start = s.regs.get .rsp - 1032#64 + 768#64 := by
      rw [show hashAddress start = _ from first.context, hash]
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    have kept := sequence.outside p (by
      rw [show start.regs.get .rsp = _ from first.stack, root]
      exact (show 648 ≤ 1032 by decide).trans (imageByte j fit))
      (by rw [ctx]; exact frameOffset p _ 768 1032 64 (by decide) (by decide) (imageByte j fit))
    have prior := Crypto.ARM64.Imported.read8_of_cell p kept
    rw [Crypto.X86_64.byteView_read, Crypto.X86_64.byteView_read] at prior
    change UInt8.ofBitVec (stop.mem.read p) = _
    rw [show stop.mem.read p = start.mem.read p from prior]
    exact startText j fit
  have link := loopExitLink t [block] ready present
  have ret : SHACompressorReturnMemory (base + 672#64) (logicalAuthority base s m extent) stop := by
    refine ⟨endPC, endText, code, sequence.live, link.2, ?_⟩
    intro j fit
    rw [frames]
    have saves : s.regs.get .rsp - 1032#64 + 648#64 = s.regs.get .rsp - 384#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [saves]
    exact frameByte_read call 384 j (by decide) (by omega)
  exact ⟨prologue.save, prologue.guard, fun _ => prologue.spill, ⟨one, ()⟩, seedSHACompressorReturn_fromMemory ret⟩

set_option maxRecDepth 8192 in
theorem singleCompressor_trace {base authA authB s t} (a b : Block)
    (ps : CompressorPlacement (base + 672#64) authA 1 s)
    (pt : CompressorPlacement (base + 672#64) authB 1 t)
    (ls : CompressorInput s [a]) (lt : CompressorInput t [b])
    (same : CompressionPublicMatch s t) :
    ∃ es, LinkedReplay base authA s es (runCompressor 1 s) ∧ LinkedReplay base authB t es (runCompressor 1 t) ∧
      es.length ≤ 10040 := by
  have lengths : [a].length = [b].length := rfl
  obtain ⟨_, es, one, two, bound⟩ := runCompressor_tracePublic [a] [b] lengths ps pt ls.ready lt.ready same
    ls.live lt.live ls.value lt.value ls.skip lt.skip
  have fetch : ∀ v, Crypto.X86_64.FieldReplay.fetch decodeChunk blockImage (base + 672#64) v =
      routineFetch base .blocks v := fun _ => rfl
  exact ⟨es, LinkedReplay.fromScalar fetch one, LinkedReplay.fromScalar fetch two, bound⟩

end Crypto.SHA512OneShot.X86_64
