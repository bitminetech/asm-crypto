import Proofs.SHA512Final.X86ExtraBlock
import Proofs.SHA512Blocks.X86OrdinaryExtraFinal
import Proofs.SHA512Blocks.X86OrdinaryFinalBytes

namespace Crypto.SHA512Final.X86_64

open X86 Crypto.Baseline
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Blocks.X86_64.Caller (ClearMemory RepairedFinalAccess RepairedFinalPath
  digestCore resetIndex pathKeepsByte callReadOnly)
open Crypto.SHA512Blocks.X86_64 (returned frame addresses)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (final)
open Crypto.SHA512OneShot.X86_64 (clearIndex clearWordBody clearBranch clearWord clearPrefix clearPrefix_effect clearWord_effect clearMemory)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (savedReg byteView_read)
open Crypto.SHA512Blocks.X86_64.Caller (clearMemoryEquation)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment observedDataGrants fragmentDataGrants_fromObservations
  fragmentPlacement_fromText fragment_keepsOtherText)

private def clearEvents (pc buffer index : Val) : List Crypto.X86_64.Event :=
  [(pc, clearWord[0]!, [⟨true, buffer + index, 8⟩]), (pc + 8#64, clearWord[1]!, []),
    (pc + 12#64, clearWord[2]!, []), (pc + 16#64, clearWord[3]!, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem clear_observed (s : Cpu) (live : s.ms = none) :
    blockObservation clearWord s = clearEvents s.rip (s.regs.get .r12) (s.regs.get .rcx) := by
  simp (config := {decide := true}) [blockObservation, clearWord, clearWordBody, clearBranch, clearEvents, bufferIndex,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.writeMem, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Ea.addr, Ea.offset,
    Value.writeView, Value.trunc_q, Scale.toVal, BitVec.add_assoc]

set_option maxRecDepth 8192 in
private theorem clearPlacement {base auth s} (entry : ClearMemory base auth s)
    (i : Fin 14) (text : loaded final base (clearPrefix s i)) :
    RepairedFinalAccess base auth (clearPrefix s i) clearWord := by
  let start := clearPrefix s i
  have view := clearPrefix_effect s entry.index entry.live entry.canonical i (by omega)
  have pc : start.rip = base + 97#64 := by
    rw [show start.rip = _ from view.cursor, if_neg (by omega : i.val ≠ 14), BitVec.add_zero, entry.pc]
  have pos : canonical start.rip = true := by
    rw [pc, ← entry.pc]
    exact entry.canonical
  have data : observedDataGrants auth clearWord start := by
    apply fragmentDataGrants_fromObservations
    · intro i member u
      simp only [clearWord, clearWordBody, List.cons_append, List.nil_append, List.mem_cons,
        List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> rfl
    · intro event present a access p byte
      have listed : a ∈ (blockObservation clearWord start).flatMap (fun e => e.2.2) :=
        List.mem_flatMap.mpr ⟨event, present, access⟩
      rw [clear_observed start view.live] at listed
      change a ∈ [⟨true, start.regs.get .r12 + start.regs.get .rcx, 8⟩] at listed
      rw [List.mem_singleton] at listed
      subst a
      obtain ⟨j, fit, rfl⟩ := byte
      change j < 8 at fit
      rw [show start.regs.get .r12 = _ from view.regs .r12 (by decide),
        show start.regs.get .rcx = _ from view.index, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.write (8 * i.val + j) (by omega)
  exact fragmentPlacement_fromText (off := 97) (by decide +kernel) pc text entry.code data
    (clearWord_effect start i view.live view.index pos).live

set_option maxRecDepth 8192 in
private theorem clearText {base auth s} (entry : ClearMemory base auth s)
    (n : Nat) (fit : n ≤ 14) : loaded final base (clearPrefix s n) := by
  induction n with
  | zero => exact entry.text
  | succ n ih =>
    have before := ih (by omega)
    exact fragment_keepsOtherText (clearPlacement entry ⟨n, by omega⟩ before) entry.code before

private theorem resetAdmission {base : Val} {rights : Authority} {back : Cpu}
    (pc : back.rip = base + 95#64) (text : loaded final base back)
    (rules : CodeAuthority final base rights) (live : back.ms = none) :
    RepairedFinalAccess base rights back [clearIndex] :=
  fragmentPlacement_fromText (show checkedFragment seedDecode final 95 [clearIndex] = true by decide +kernel)
    pc text rules ⟨⟨[], rfl, by simp⟩, trivial⟩ (resetIndex back live).2.2.1

private theorem resetClearMemory {base : Val} {rights : Authority} {back : Cpu}
    (pc : back.rip = base + 95#64) (text : loaded final base back)
    (rules : CodeAuthority final base rights) (live : back.ms = none)
    (write : ∀ j < 112,
      canonical ((run [clearIndex] back).regs.get .r12 + BitVec.ofNat 64 j) = true ∧
      rights.writable ((run [clearIndex] back).regs.get .r12 + BitVec.ofNat 64 j)) :
    ClearMemory base rights (run [clearIndex] back) := by
  have reset := resetIndex back live
  refine ⟨fragment_keepsOtherText (resetAdmission pc text rules live) rules text, rules, ?_, reset.2.2.1,
    (congrArg (·.get .rcx) reset.1).trans (Regs.get_set_same _ _ _), write⟩
  rw [reset.2.1, pc, BitVec.add_assoc]
  rfl

private theorem clearPath {base : Val} {rights : Authority} {start : Cpu} (clear : ClearMemory base rights start)
    (n : Nat) (fit : n ≤ 14) : RepairedFinalPath base rights start (clearPrefix start n) := by
  induction n with
  | zero => exact ⟨[], [], .nil _⟩
  | succ n ih =>
    exact (ih (by omega)).trans
      (MachineSeedPath.fragment (clearPlacement clear ⟨n, by omega⟩ (clearText clear n (by omega))))

private theorem finishExtraClear {base : Val} {rights : Authority} {start : Cpu}
    (entry : ClearMemory (base) rights start) :
    let out := clearPrefix start 14
    out.rip = base + 115#64 ∧ out.ms = none ∧
      out.regs.get .rbx = start.regs.get .rbx ∧ out.regs.get .rbp = start.regs.get .rbp ∧
      out.regs.get .r12 = start.regs.get .r12 ∧ out.regs.get .rsp = start.regs.get .rsp := by
  have effect := clearPrefix_effect start entry.index entry.live entry.canonical 14 (by decide)
  refine ⟨?_, effect.live, effect.regs .rbx (by decide), effect.regs .rbp (by decide),
    effect.regs .r12 (by decide), effect.regs .rsp (by decide)⟩
  rw [effect.cursor, entry.pc, if_pos rfl, BitVec.add_assoc]
  rfl


theorem blocksFrameAt (s core : Cpu) {base : Val} (site : BlocksSite base s core) :
    frame core = regionSlice (stack s) 0 696 := by
  unfold frame Crypto.Poly1305.X86_64.callerStack regionSlice
  rw [site.stack, BitVec.sub_sub, BitVec.sub_sub]
  change (⟨s.regs.get .rsp - 760#64, 696⟩ : Region) = ⟨(stack s).base + 0#64, 696⟩
  rw [BitVec.add_zero]
  rfl

theorem blocksChainAt (s core : Cpu) {base : Val} (site : BlocksSite base s core) :
    (addresses core).hashRegion = regionSlice (context s) 0 64 := by
  change (⟨core.regs.get .rdi, 64⟩ : Region) = ⟨s.regs.get .rdi + 0#64, 64⟩
  rw [site.state, BitVec.add_zero]

set_option maxRecDepth 8192 in
theorem extra_keeps_image {base a s input} (entry : BorrowEntry base a s input)
    (long : 112 ≤ input.count.toNat % 128) (p : Val) (inside : (blockImage base).Contains p) :
    (returned 1 (digestCore true (selected s input))).mem.read p = s.mem.read p := by
  let stage := selected s input
  let core := digestCore true stage
  have extra := extra_block entry long
  have site := extra.placed.geometry
  have geo := extra.borrow.entry.geometry
  have frameApart : ¬(frame core).Contains p := fun h =>
    entry.frameImage p ⟨regionSlice_inside _ 0 696 entry.stackValid
        (by change 0 + 696 ≤ 760; decide) p (blocksFrameAt s core site ▸ h), inside⟩
  have hashApart : ¬(addresses core).hashRegion.Contains p := fun h =>
    entry.stateImage p ⟨regionSlice_inside _ 0 64 entry.contextValid
        (by change 0 + 64 ≤ 200; decide) p (blocksChainAt s core site ▸ h), inside⟩
  have offFrame := caller_outside_delta _ geo.frameValid p frameApart
  have offHash := caller_outside_delta _ geo.hashValid p hashApart
  have noWrite := entry.imageImmutable p inside
  have choose := selection entry.toEntry
  have setup := (MachineSeedPath.fragment extra.placed.buffers).trans (MachineSeedPath.fragment extra.placed.countArgs)
  have before : core.mem.read p = s.mem.read p :=
    (callReadOnly extra.placed.call p noWrite).trans
      ((pathKeepsByte setup p noWrite).trans (pathKeepsByte choose.path p noWrite))
  have result : (returned 1 core).mem.read p = core.mem.read p := extra.borrow.result.outside p offFrame offHash
  exact result.trans before

private theorem clearMemoryOctet (m : Mem) (ptr : Val) (j : Nat) (fits : j < 112) :
    (clearMemory m ptr 14).read (ptr + BitVec.ofNat 64 j) = 0#8 := by
  let i := j / 8
  let k : Fin 8 := ⟨j % 8, Nat.mod_lt _ (by decide)⟩
  have num : 8 * i + k.val = j := by dsimp [i, k]; omega
  have form : ptr + BitVec.ofNat 64 j = ptr + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k.val := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, num]
  rw [← byteView_read, clearMemoryEquation, form,
    Crypto.HMACSHA256.ARM64.writeWords_byte _ _ _ 14 i k (by dsimp [i]; omega) (by decide)]
  exact (show ∀ k : Fin 8, (0#64).extractLsb' (8 * k.val) 8 = 0#8 by decide +kernel) k

private theorem clearLoopOctet (state : Cpu) (index : state.regs.get .rcx = 0#64)
    (live : state.ms = none) (ip : canonical state.rip = true) (j : Nat) (fit : j < 112) :
    (clearPrefix state 14).mem.read (state.regs.get .r12 + BitVec.ofNat 64 j) = 0#8 :=
  (congrArg (fun mem : Mem => mem.read (state.regs.get .r12 + BitVec.ofNat 64 j))
    (clearPrefix_effect state index live ip 14 (by decide)).memory).trans
    (clearMemoryOctet state.mem (state.regs.get .r12) j fit)

def clearAfterExtra (s : Cpu) (input : Input) :=
  clearPrefix (run [clearIndex] (returned 1 (digestCore true (selected s input)))) 14

structure ClearedAt (base : Val) (a : Authority) (s back : Cpu) : Prop where
  reset : RepairedFinalAccess base a back [clearIndex]
  permit : ∀ i < 14, RepairedFinalAccess base a
    (clearPrefix (run [clearIndex] back) i) clearWord
  closed : RepairedFinalPath base a back (clearPrefix (run [clearIndex] back) 14)
  text : loaded final base (clearPrefix (run [clearIndex] back) 14)
  pc : (clearPrefix (run [clearIndex] back) 14).rip = base + 115#64
  live : (clearPrefix (run [clearIndex] back) 14).ms = none
  stack : (clearPrefix (run [clearIndex] back) 14).regs.get .rsp = s.regs.get .rsp - 56#64
  state : (clearPrefix (run [clearIndex] back) 14).regs.get .rbx = s.regs.get .rdi
  digest : (clearPrefix (run [clearIndex] back) 14).regs.get .rbp = s.regs.get .rsi
  buffer : (clearPrefix (run [clearIndex] back) 14).regs.get .r12 = s.regs.get .rdi + 72#64
  zero : ∀ j < 112, (clearPrefix (run [clearIndex] back) 14).mem.read
    (s.regs.get .rdi + 72#64 + BitVec.ofNat 64 j) = 0#8
  image : ∀ p, (blockImage base).Contains p → (clearPrefix (run [clearIndex] back) 14).mem.read p = s.mem.read p

abbrev Cleared (base : Val) (a : Authority) (s : Cpu) (input : Input) :=
  ClearedAt base a s (returned 1 (digestCore true (selected s input)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem assemble_clear {base : Val} {a : Authority} {s back : Cpu} {input : Input}
    (state : ExtraReturn base s back) (entry : BorrowEntry base a s input)
    (text : loaded final base back)
    (nativeImage : ∀ p, (blockImage base).Contains p → back.mem.read p = s.mem.read p) :
    ClearedAt base a s back := by
  let start := run [clearIndex] back
  have reset := resetIndex back state.live
  have keeps (r : GPR) (different : r ≠ .rcx) : start.regs.get r = back.regs.get r :=
    (congrArg (·.get r) reset.1).trans (Regs.get_set_ne _ .rcx r _ (Ne.symm different))
  have buffer := (keeps .r12 (by decide)).trans state.buffer
  have grants (j : Nat) (fit : j < 112) :
      canonical (start.regs.get .r12 + BitVec.ofNat 64 j) = true ∧ a.writable (start.regs.get .r12 + BitVec.ofNat 64 j) := by
    rw [buffer, BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add]
    exact entry.contextWrite _ (caller_region_contains_offset _ entry.contextValid _
      (by change 72 + j < 200; omega))
  have ready := resetClearMemory state.pc text entry.code state.live grants
  have resetAccess := resetAdmission state.pc text entry.code state.live
  let out := clearPrefix start 14
  have close : RepairedFinalPath base a back out := (MachineSeedPath.fragment resetAccess).trans
    (clearPath ready 14 (by decide))
  obtain ⟨pc, live, ctx, digest, data, stack⟩ := finishExtraClear ready
  have image (p : Val) (inside : (blockImage base).Contains p) : out.mem.read p = s.mem.read p :=
    (pathKeepsByte close p (entry.imageImmutable p inside)).trans (nativeImage p inside)
  have zero (j : Nat) (fit : j < 112) :
      out.mem.read (s.regs.get .rdi + 72#64 + BitVec.ofNat 64 j) = 0#8 :=
    (congrArg (fun p : Val => out.mem.read (p + BitVec.ofNat 64 j)) buffer.symm).trans
      (clearLoopOctet start ready.index ready.live ready.canonical j fit)
  exact ⟨resetAccess,
    (fun i fit => clearPlacement ready ⟨i, fit⟩ (clearText ready i (by omega))),
    close, clearText ready 14 (by decide), pc, live,
    stack.trans ((keeps .rsp (by decide)).trans state.stack),
    ctx.trans ((keeps .rbx (by decide)).trans state.state),
    digest.trans ((keeps .rbp (by decide)).trans state.digest), data.trans buffer, zero, image⟩

private theorem final_loaded_of_kept {base : Val} {s back : Cpu}
    (valid : (blockImage base).Valid) (text : loaded final base s)
    (kept : ∀ p, (blockImage base).Contains p → back.mem.read p = s.mem.read p) :
    loaded final base back := by
  intro i fits
  have n : Crypto.Keccak256.byteLength final ≤ 2064 := by decide +kernel
  have inside := caller_region_contains_offset (blockImage base) valid i (by change i < 2064; omega)
  exact (congrArg UInt8.ofBitVec (kept _ inside)).trans (text i fits)

set_option maxRecDepth 8192 in
abbrev clear_extra {base a s input} (entry : BorrowEntry base a s input)
    (long : 112 ≤ input.count.toNat % 128) :=
  @assemble_clear base a s (returned 1 (digestCore true (selected s input))) input
    (extra_return entry long) entry (final_loaded_of_kept entry.imageValid entry.text (extra_keeps_image entry long))
    (extra_keeps_image entry long)

end Crypto.SHA512Final.X86_64
