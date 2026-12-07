import Proofs.SHA512Blocks.X86OrdinaryFinalSubcall

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (final)
open Crypto.SHA512OneShot.X86_64 (clearIndex clearWordBody clearBranch clearWord clearPrefix clearPrefix_effect clearWord_effect clearMemory)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (savedReg)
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

structure ClearMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  text : loaded final base s
  code : CodeAuthority final base auth
  pc : s.rip = base + 97#64
  live : s.ms = none
  index : s.regs.get .rcx = 0#64
  write : ∀ j < 112, canonical (s.regs.get .r12 + BitVec.ofNat 64 j) = true ∧
    auth.writable (s.regs.get .r12 + BitVec.ofNat 64 j)

theorem ClearMemory.canonical {base auth s} (entry : ClearMemory base auth s) : canonical s.rip = true := by
  rw [entry.pc]
  exact (entry.code.code 97 (by decide +kernel)).1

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

set_option maxRecDepth 8192 in
private theorem ordinarySelectedPath {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    let f := arbitraryFinalEntry s (ordinaryLength m)
    RepairedFinalPath (base + 496#64) (logicalAuthority base s m extent) f (selected f (ordinaryLength m)) := by
  let f := arbitraryFinalEntry s (ordinaryLength m)
  let stage := ordinarySelected caller
  let n := paddingCount (ordinaryLength m)
  have zeros (k : Nat) (fits : k ≤ n) :
      RepairedFinalPath (base + 496#64) (logicalAuthority base s m extent)
        (finalMarked f) (zeroPrefix (finalMarked f) k) := by
    induction k with
    | zero => exact ⟨[], [], .nil _⟩
    | succ k ih => exact (ih (by omega)).trans ((MachineSeedPath.fragment (stage.placement.test k (by omega))).trans
        (MachineSeedPath.fragment (stage.placement.clear k (by omega))))
  exact (MachineSeedPath.fragment stage.placement.save).trans ((MachineSeedPath.fragment stage.placement.marker).trans
    ((zeros n (Nat.le_refl _)).trans ((MachineSeedPath.fragment (stage.placement.test n (Nat.le_refl _))).trans
      (MachineSeedPath.fragment stage.placement.choose))))

theorem ordinarySelectedImageByte {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (p : Val) (inside : (callMemory base s extent).image.Contains p) :
    (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)).mem.read p = s.mem.read p := by
  have before := ordinaryFinalDispatch caller
  have closed : arbitraryUpdated s (ordinaryLength m) = tailReturned (afterBlocks (updateEntry s)) (tailLength m) :=
    congrArg (tailReturned (afterBlocks (updateEntry s))) (ordinaryTailLength caller)
  have keep := imageUnwritable caller p inside
  exact (pathKeepsByte (ordinarySelectedPath caller) p keep).trans
    ((callReadOnly before.call p keep).trans ((pathKeepsByte (MachineSeedPath.fragment before.args) p keep).trans
      ((congrArg (fun u : Cpu => u.mem.read p) closed).trans (ordinaryUpdateImageByte caller p inside))))

theorem ordinaryExtraDispatch {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (long : 112 ≤ tailLength m) :
    let f := arbitraryFinalEntry s (ordinaryLength m)
    FinalDigestDispatch base (logicalAuthority base s m extent) s (selected f (ordinaryLength m)) true := by
  let view := ordinarySelected caller
  have notShort : ¬ tailLength m < 112 := by omega
  exact ordinaryDigestDispatch caller ⟨view.text, view.cursor.trans (by rw [if_neg notShort]; rfl), view.live,
    view.stack, view.context, view.buffer⟩

theorem resetIndex (s : Cpu) (live : s.ms = none) :
    let t := run [clearIndex] s
    t.regs = s.regs.set .rcx 0#64 ∧ t.rip = s.rip + 2#64 ∧ t.ms = none ∧ t.mem = s.mem := by
  simp (config := {decide := true}) [clearIndex, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Flags.logic,
    Value.writeView, Value.trunc, Size.mask, BitVec.xor_self]

theorem clearKeepsByte (mem : Mem) (base p : Val) (outside : 112 ≤ (p - base).toNat)
    (n : Nat) (fit : n ≤ 14) : (clearMemory mem base n).read p = mem.read p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have diff : 8 ≤ (p - (base + BitVec.ofNat 64 (8 * n))).toNat := by
      have h := Crypto.SHA512OneShot.frameOffset p base (8 * n) 112 8 (by omega) (by omega) outside
      exact h
    exact (Crypto.HMACSHA256.X86_64.store64_outside _ _ _ p diff).trans (ih (by omega))

structure OrdinaryExtraFinal (base : Val) (rights : Authority) (s : Cpu) (m : ByteList) : Prop where
  placement : FinalExtraPlacement (base + 496#64) rights (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))
  text : loaded final (base + 496#64) (cleared (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)))
  cursor : (cleared (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).rip = base + 496#64 + 115#64
  context : (cleared (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).regs.get .rbx =
    s.regs.get .rsp - 264#64
  buffer : (cleared (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).regs.get .r12 =
    s.regs.get .rsp - 192#64
  output : (cleared (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).regs.get .rbp = s.regs.get .rsi
  stack : (cleared (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).regs.get .rsp =
    s.regs.get .rsp - 328#64
  live : (cleared (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).ms = none
  image : ∀ p, (⟨base, 2624⟩ : Region).Contains p →
    (cleared (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).mem.read p = s.mem.read p
  preserves : ∀ p, FinalPrivateGaps s p →
    (cleared (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).mem.read p =
      (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)).mem.read p
  count : (cleared (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).mem.readSize .q
    (s.regs.get .rsp - 264#64 + 64#64) = ordinaryLength m
  clearEntry : ClearMemory (base + 496#64) rights
    (clearStart (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)))
  clearBuffer : (clearStart (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).regs.get .r12 =
    s.regs.get .rsp - 192#64
  clearHasMemory : (clearStart (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).mem =
    (extraReturned (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).mem

private theorem fragmentsAppend {base : Val} {rights : Authority} {s : Cpu} {a b : List Instr}
    (first : RepairedFinalAccess base rights s a) (last : RepairedFinalAccess base rights (run a s) b) :
    RepairedFinalAccess base rights s (a ++ b) := by
  induction first with
  | nil => exact last
  | next one rest ih => exact .next one (ih last)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
private theorem extraReturnedKeepsImage {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (long : 112 ≤ tailLength m) (p : Val)
    (image : (callMemory base s extent).image.Contains p) :
    (extraReturned (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).mem.read p =
      s.mem.read p := by
  let f := arbitraryFinalEntry s (ordinaryLength m)
  let selected := selected f (ordinaryLength m)
  let core := digestCore true selected
  let returned := Crypto.SHA512Blocks.X86_64.returned 1 core
  have dispatch := ordinaryExtraDispatch caller long
  have sub := ordinaryDigestSubcall caller dispatch (ordinarySelectedImageByte caller)
  have result := sub.result
  have baseStack : frame core = regionSlice (callMemory base s extent).frame 0 696 := by
    unfold frame Crypto.Poly1305.X86_64.callerStack regionSlice
    rw [show core.regs.get .rsp = _ from dispatch.geometry.stack, BitVec.sub_sub, BitVec.sub_sub]
    change (⟨s.regs.get .rsp - 1032#64, 696⟩ : Region) =
      ⟨(callMemory base s extent).frame.base + 0#64, 696⟩
    rw [BitVec.add_zero]
    rfl
  have hash : (addresses core).hashRegion = regionSlice (callMemory base s extent).frame 768 64 :=
    congrArg (fun p : Val => Region.mk p 64) (dispatch.geometry.state.trans (callerFrameAddress s 264 (by decide)))
  have frameApart : ¬ (frame core).Contains p := fun h =>
    caller.memory.frameImage p ⟨regionSlice_inside _ 0 696 caller.memory.frameValid
      (by change 0 + 696 ≤ 1032; decide) p (baseStack ▸ h), image⟩
  have hashApart : ¬ (addresses core).hashRegion.Contains p := fun h =>
    caller.memory.frameImage p ⟨regionSlice_inside _ 768 64 caller.memory.frameValid
      (by change 768 + 64 ≤ 1032; decide) p (hash ▸ h), image⟩
  exact (result.outside p (caller_outside_delta _ sub.entry.geometry.frameValid p frameApart)
    (caller_outside_delta _ sub.entry.geometry.hashValid p hashApart)).trans
      ((ordinaryDigestImageByte caller dispatch p image).trans (ordinarySelectedImageByte caller p image))

private theorem clear_read_transport (out loop back chosen : Mem) (p : Val)
    (clearing : out.read p = loop.read p) (reset : loop = back) (read : back.read p = chosen.read p) :
    out.read p = chosen.read p :=
  clearing.trans ((congrArg (fun m : Mem => m.read p) reset).trans read)

private theorem extraReturned_core (chosen : Cpu) : extraReturned chosen = returned 1 (digestCore true chosen) := rfl

private theorem clearStart_reset (chosen : Cpu) : clearStart chosen = run [clearIndex] (extraReturned chosen) := rfl

private theorem extraReturned_alive (chosen : Cpu) (sub : Subcall (digestCore true chosen) 1#64) :
    (extraReturned chosen).ms = none := by
  have size : (1#64).toNat = 1 := rfl
  have alive : (returned (1#64).toNat (digestCore true chosen)).ms = none := sub.result.live
  have normalized := (congrArg (fun n : Nat => (returned n (digestCore true chosen)).ms) size).symm.trans alive
  exact (congrArg Cpu.ms (extraReturned_core chosen)).trans normalized

private theorem clearStart_mem (chosen : Cpu) (live : (extraReturned chosen).ms = none) :
    (clearStart chosen).mem = (extraReturned chosen).mem :=
  (congrArg Cpu.mem (clearStart_reset chosen)).trans (resetIndex (extraReturned chosen) live).2.2.2

private theorem extraReturned_keeps {base : Val} {s chosen : Cpu} {rights : Authority}
    (dispatch : FinalDigestDispatch base rights s chosen true)
    (sub : Subcall (digestCore true chosen) 1#64)
    (live : chosen.ms = none) (stack : chosen.regs.get .rsp = s.regs.get .rsp - 328#64)
    (p : Val) (gaps : FinalPrivateGaps s p) : (extraReturned chosen).mem.read p = chosen.mem.read p :=
  (congrArg (fun u : Cpu => u.mem.read p) (extraReturned_core chosen)).trans
    (ordinaryDigestReturnKeepsByte dispatch sub live stack p gaps)

private theorem clearPreservesWord (root chosen : Cpu) (p : Val)
    (gap : 128 ≤ (p - (root.regs.get .rsp - 192#64)).toNat)
    (buf : (clearStart chosen).regs.get .r12 = root.regs.get .rsp - 192#64)
    (clearing : ∀ q, 112 ≤ (q - (clearStart chosen).regs.get .r12).toNat →
      (cleared chosen).mem.read q = (clearStart chosen).mem.read q)
    (reset : (clearStart chosen).mem = (extraReturned chosen).mem)
    (kept : (extraReturned chosen).mem.read p = chosen.mem.read p) :
    (cleared chosen).mem.read p = chosen.mem.read p := by
  have outside : 112 ≤ (p - (clearStart chosen).regs.get .r12).toNat :=
    (congrArg (fun q : Val => 112 ≤ (p - q).toNat) buf).mpr ((by decide : 112 ≤ 128).trans gap)
  exact clear_read_transport (cleared chosen).mem (clearStart chosen).mem (extraReturned chosen).mem chosen.mem p
    (clearing p outside) reset kept

private theorem extraClearPreserved {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (long : 112 ≤ tailLength m)
    (p : Val) (gaps : FinalPrivateGaps s p)
    (buf : (clearStart (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).regs.get .r12 =
      s.regs.get .rsp - 192#64)
    (clearing : ∀ p, 112 ≤ (p -
      (clearStart (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).regs.get .r12).toNat →
      (cleared (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).mem.read p =
      (clearStart (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).mem.read p) :
    (cleared (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).mem.read p =
      (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)).mem.read p := by
  let chosen := selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
  have stage := ordinarySelected caller
  have dispatch := ordinaryExtraDispatch caller long
  have sub := ordinaryDigestSubcall caller dispatch (ordinarySelectedImageByte caller)
  exact clearPreservesWord s chosen p gaps.buffer buf clearing (clearStart_mem chosen (extraReturned_alive chosen sub))
    (extraReturned_keeps dispatch sub stage.live stage.stack p gaps)

private theorem extraCountGaps (s : Cpu) (j : Fin 8) :
    FinalPrivateGaps s (s.regs.get .rsp - 200#64 + BitVec.ofNat 64 j.val) := by
  have cancel (p a b : Val) : p + a - (p + b) = a - b := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      p + a = a + p := by ac_rfl
      _ = (a - b + b) + p := by rw [BitVec.sub_add_cancel]
      _ = (a - b) + (p + b) := by ac_rfl
  constructor <;> simp only [BitVec.sub_eq_add_neg (s.regs.get .rsp), BitVec.add_assoc, cancel] <;>
    revert j <;> decide +kernel

private theorem finalCountSlot (sp : Val) : sp - 264#64 + 64#64 = sp - 200#64 := by
  rw [BitVec.sub_eq_add_neg sp, BitVec.add_assoc, show -(264#64) + 64#64 = -(200#64) from by decide +kernel]
  exact (BitVec.sub_eq_add_neg sp 200#64).symm

private theorem word_preserved_at (left right : Mem) (p q value : Val) (sameAddr : p = q)
    (reads : ∀ j < 8, left.read (q + BitVec.ofNat 64 j) = right.read (q + BitVec.ofNat 64 j))
    (expected : right.readSize .q p = value) : left.readSize .q p = value := by
  subst p
  exact (Mem.readN_congr _ _ _ 8 reads).trans expected

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem extraClearCount {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (long : 112 ≤ tailLength m)
    (buf : (clearStart (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).regs.get .r12 =
      s.regs.get .rsp - 192#64)
    (clearing : ∀ p, 112 ≤ (p -
      (clearStart (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).regs.get .r12).toNat →
      (cleared (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).mem.read p =
      (clearStart (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).mem.read p) :
    (cleared (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).mem.readSize .q
      (s.regs.get .rsp - 264#64 + 64#64) = ordinaryLength m := by
  let chosen := selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
  let p := s.regs.get .rsp - 264#64 + 64#64
  let q := s.regs.get .rsp - 200#64
  generalize current : (cleared (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).mem = outMem
  generalize previous : chosen.mem = inMem
  have keep (j : Nat) (fit : j < 8) : outMem.read (q + BitVec.ofNat 64 j) =
      inMem.read (q + BitVec.ofNat 64 j) := by
    let addr := q + BitVec.ofNat 64 j
    have h := extraClearPreserved caller long addr (extraCountGaps s ⟨j, fit⟩) buf clearing
    exact (congrArg (fun mem : Mem => mem.read addr) current).symm.trans
      (h.trans (congrArg (fun mem : Mem => mem.read addr) previous))
  have prior : inMem.readSize .q p = ordinaryLength m :=
    (congrArg (fun mem : Mem => mem.readSize .q p) previous).symm.trans ((ordinarySelected caller).count)
  exact word_preserved_at outMem inMem p q (ordinaryLength m) (finalCountSlot (s.regs.get .rsp)) keep prior

private structure ExtraClearSetup (base : Val) (rights : Authority) (root chosen : Cpu) : Prop where
  args : RepairedFinalAccess (base + 496#64) rights chosen extraArguments
  call : SeedCallPlacement final (base + 496#64) rights (extraCall chosen) 90 193#64
  subcall : Subcall (extraEntry chosen) 1#64
  reset : RepairedFinalAccess (base + 496#64) rights (extraReturned chosen) [clearIndex]
  ready : ClearMemory (base + 496#64) rights (clearStart chosen)
  buffer : (clearStart chosen).regs.get .r12 = root.regs.get .rsp - 192#64
  context : (clearStart chosen).regs.get .rbx = root.regs.get .rsp - 264#64
  output : (clearStart chosen).regs.get .rbp = root.regs.get .rsi
  stack : (clearStart chosen).regs.get .rsp = root.regs.get .rsp - 328#64
  memory : (clearStart chosen).mem = (extraReturned chosen).mem

private theorem returnedSingleton {core : Cpu} (sub : Subcall core 1#64) :
    CompressorResult core (returned 1 core) (argumentBlocks (snapshot core 1#64)) := by
  have count : (1#64).toNat = 1 := rfl
  exact count ▸ sub.result

private theorem extraReturnedResult {chosen : Cpu} (sub : Subcall (digestCore true chosen) 1#64) :
    CompressorResult (digestCore true chosen) (extraReturned chosen)
      (argumentBlocks (snapshot (digestCore true chosen) 1#64)) :=
  (extraReturned_core chosen).symm ▸ returnedSingleton sub

private theorem resetKeepsRegister (s : Cpu) (alive : s.ms = none) (r : GPR) (different : r ≠ .rcx) :
    (run [clearIndex] s).regs.get r = s.regs.get r :=
  (congrArg (·.get r) (resetIndex s alive).1).trans (Regs.get_set_ne _ .rcx r _ (Ne.symm different))

set_option maxRecDepth 8192 in
private theorem clearSetupReg {chosen : Cpu} (alive : (extraReturned chosen).ms = none)
    (r : GPR) (different : r ≠ .rcx) : (clearStart chosen).regs.get r = (extraReturned chosen).regs.get r :=
  (congrArg (fun s : Cpu => s.regs.get r) (clearStart_reset chosen)).trans
    (resetKeepsRegister (extraReturned chosen) alive r different)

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

private theorem ordinaryClearBufferWrite {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (dest : Val) (atFrame : dest = s.regs.get .rsp - 192#64)
    (j : Nat) (fit : j < 112) : canonical (dest + BitVec.ofNat 64 j) = true ∧
      (logicalAuthority base s m extent).writable (dest + BitVec.ofNat 64 j) := by
  rw [atFrame, callerFrameAddress s 192 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
  have inside := caller_region_contains_offset _ caller.memory.frameValid (840 + j) (by change 840 + j < 1032; omega)
  exact ⟨caller.canonical _ (.inr (.inr inside)), .inr inside⟩

private theorem resetStackSlot (sp : Val) : (sp - 336#64) + 8#64 = sp - 328#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem extraClearStack {base : Val} {rights : Authority} {s selected : Cpu}
    (dispatch : FinalDigestDispatch base rights s selected true)
    (sub : Subcall (digestCore true selected) 1#64) :
    (clearStart selected).regs.get .rsp = s.regs.get .rsp - 328#64 := by
  have result := extraReturnedResult sub
  have middle := congrArg (· + 8#64) dispatch.geometry.stack
  exact (clearSetupReg (chosen := selected) result.live .rsp (by decide)).trans
    (result.stack.trans (middle.trans (resetStackSlot (s.regs.get .rsp))))

private theorem extraClearArgs {base : Val} {rights : Authority} {s selected : Cpu}
    (dispatch : FinalDigestDispatch base rights s selected true) :
    RepairedFinalAccess (base + 496#64) rights selected extraArguments :=
  fragmentsAppend dispatch.buffers dispatch.countArgs

private theorem extraClearCall {base : Val} {rights : Authority} {s selected : Cpu}
    (dispatch : FinalDigestDispatch base rights s selected true) :
    SeedCallPlacement final (base + 496#64) rights (extraCall selected) 90 193#64 :=
  dispatch.call

private theorem extraClearSubcall {selected : Cpu}
    (sub : Subcall (digestCore true selected) 1#64) : Subcall (extraEntry selected) 1#64 :=
  sub

private theorem extraClearIndexMemory {base : Val} {rights : Authority} {returned loop : Cpu}
    (state : loop = run [clearIndex] returned)
    (pc : returned.rip = base + 95#64) (text : loaded final base returned)
    (rules : CodeAuthority final base rights) (live : returned.ms = none)
    (writable : ∀ j < 112, canonical (loop.regs.get .r12 + BitVec.ofNat 64 j) = true ∧
      rights.writable (loop.regs.get .r12 + BitVec.ofNat 64 j)) :
    ClearMemory base rights loop := by
  subst loop
  exact resetClearMemory pc text rules live writable

private theorem extraClearBufferReg {base : Val} {rights : Authority} {s selected : Cpu}
    (dispatch : FinalDigestDispatch base rights s selected true)
    (sub : Subcall (digestCore true selected) 1#64)
    (buffer : selected.regs.get .r12 = s.regs.get .rsp - 192#64) :
    (clearStart selected).regs.get .r12 = s.regs.get .rsp - 192#64 := by
  have result := extraReturnedResult sub
  have keep : (extraReturned selected).regs.get .r12 = (digestCore true selected).regs.get .r12 := result.saved 2
  exact (clearSetupReg (chosen := selected) result.live .r12 (by decide)).trans
    (keep.trans ((dispatch.preserved .r12 (by simp)).trans buffer))

private theorem extraClearContextReg {base : Val} {rights : Authority} {s selected : Cpu}
    (dispatch : FinalDigestDispatch base rights s selected true)
    (sub : Subcall (digestCore true selected) 1#64)
    (context : selected.regs.get .rbx = s.regs.get .rsp - 264#64) :
    (clearStart selected).regs.get .rbx = s.regs.get .rsp - 264#64 := by
  have result := extraReturnedResult sub
  have keep : (extraReturned selected).regs.get .rbx = (digestCore true selected).regs.get .rbx := result.saved 0
  exact (clearSetupReg (chosen := selected) result.live .rbx (by decide)).trans
    (keep.trans ((dispatch.preserved .rbx (by simp)).trans context))

private theorem extraClearOutputReg {base : Val} {rights : Authority} {s selected : Cpu}
    (dispatch : FinalDigestDispatch base rights s selected true)
    (sub : Subcall (digestCore true selected) 1#64)
    (output : selected.regs.get .rbp = s.regs.get .rsi) :
    (clearStart selected).regs.get .rbp = s.regs.get .rsi := by
  have result := extraReturnedResult sub
  have keep : (extraReturned selected).regs.get .rbp = (digestCore true selected).regs.get .rbp := result.saved 1
  exact (clearSetupReg (chosen := selected) result.live .rbp (by decide)).trans
    (keep.trans ((dispatch.preserved .rbp (by simp)).trans output))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3800000 in
private theorem extraClearSetupFromCall {base : Val} {rights : Authority} {s selected : Cpu}
    (dispatch : FinalDigestDispatch base rights s selected true)
    (sub : Subcall (digestCore true selected) 1#64)
    (rules : CodeAuthority final (base + 496#64) rights)
    (afterText : loaded final (base + 496#64) (extraReturned selected))
    (buffer : selected.regs.get .r12 = s.regs.get .rsp - 192#64)
    (context : selected.regs.get .rbx = s.regs.get .rsp - 264#64)
    (output : selected.regs.get .rbp = s.regs.get .rsi)
    (writable : ∀ dest : Val, dest = s.regs.get .rsp - 192#64 → ∀ j < 112,
      canonical (dest + BitVec.ofNat 64 j) = true ∧ rights.writable (dest + BitVec.ofNat 64 j)) :
    ExtraClearSetup base rights s selected := by
  have result := extraReturnedResult sub
  have pc : (extraReturned selected).rip = base + 496#64 + 95#64 := result.cursor.trans dispatch.ret
  have live : (extraReturned selected).ms = none := result.live
  have buf := extraClearBufferReg dispatch sub buffer
  have clear : ClearMemory (base + 496#64) rights (clearStart selected) :=
    extraClearIndexMemory (clearStart_reset selected) pc afterText rules live (writable _ buf)
  exact ⟨extraClearArgs dispatch, extraClearCall dispatch, extraClearSubcall sub,
    resetAdmission pc afterText rules live, clear, buf, extraClearContextReg dispatch sub context,
    extraClearOutputReg dispatch sub output, extraClearStack dispatch sub, clearStart_mem selected live⟩

private theorem ordinaryExtraReturnedText {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (long : 112 ≤ tailLength m) :
    loaded final (base + 496#64) (extraReturned (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))) := by
  have rules := codeAuthority caller final 496 (by decide +kernel)
  have intact := extraReturnedKeepsImage caller long
  exact fun j fit => (congrArg UInt8.ofBitVec (intact _ (rules.code j fit).2)).trans (caller.image.finish j fit)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3800000 in
private theorem ordinaryExtraClearSetup {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (long : 112 ≤ tailLength m) :
    ExtraClearSetup base (logicalAuthority base s m extent) s
      (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)) := by
  have stage := ordinarySelected caller
  have dispatch := ordinaryExtraDispatch caller long
  have sub := ordinaryDigestSubcall caller dispatch (ordinarySelectedImageByte caller)
  have rules := codeAuthority caller final 496 (by decide +kernel)
  exact extraClearSetupFromCall dispatch sub rules (ordinaryExtraReturnedText caller long)
    stage.buffer stage.context stage.output (ordinaryClearBufferWrite caller)

private theorem clearPath {base : Val} {rights : Authority} {start : Cpu} (clear : ClearMemory base rights start)
    (n : Nat) (fit : n ≤ 14) : RepairedFinalPath base rights start (clearPrefix start n) := by
  induction n with
  | zero => exact ⟨[], [], .nil _⟩
  | succ n ih =>
    exact (ih (by omega)).trans
      (MachineSeedPath.fragment (clearPlacement clear ⟨n, by omega⟩ (clearText clear n (by omega))))

private theorem finishExtraClear {base : Val} {rights : Authority} {start : Cpu}
    (entry : ClearMemory (base + 496#64) rights start) :
    let out := clearPrefix start 14
    out.rip = base + 496#64 + 115#64 ∧ out.ms = none ∧
      out.regs.get .rbx = start.regs.get .rbx ∧ out.regs.get .rbp = start.regs.get .rbp ∧
      out.regs.get .r12 = start.regs.get .r12 ∧ out.regs.get .rsp = start.regs.get .rsp := by
  have effect := clearPrefix_effect start entry.index entry.live entry.canonical 14 (by decide)
  refine ⟨?_, effect.live, effect.regs .rbx (by decide), effect.regs .rbp (by decide),
    effect.regs .r12 (by decide), effect.regs .rsp (by decide)⟩
  rw [effect.cursor, entry.pc, if_pos rfl, BitVec.add_assoc]
  rfl

private theorem completeClearByte {base : Val} {rights : Authority} {start : Cpu} (clear : ClearMemory base rights start)
    (p : Val) (outside : 112 ≤ (p - start.regs.get .r12).toNat) :
    (clearPrefix start 14).mem.read p = start.mem.read p := by
  have effect := clearPrefix_effect start clear.index clear.live clear.canonical 14 (by decide)
  exact (congrArg (fun mem : Mem => mem.read p) effect.memory).trans
    (clearKeepsByte _ _ p outside 14 (by decide))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem ordinaryExtraFinal {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (long : 112 ≤ tailLength m) :
    OrdinaryExtraFinal base (logicalAuthority base s m extent) s m := by
  let chosen := selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
  let rights := logicalAuthority base s m extent
  have start := ordinaryExtraClearSetup caller long
  have finish := finishExtraClear start.ready
  have clearReplay : RepairedFinalPath (base + 496#64) rights (extraReturned chosen) (cleared chosen) :=
    (MachineSeedPath.fragment start.reset).trans (clearPath start.ready 14 (by decide))
  have beforeImage := extraReturnedKeepsImage caller long
  have image (p : Val) (inside : (⟨base, 2624⟩ : Region).Contains p) : (cleared chosen).mem.read p = s.mem.read p :=
    (pathKeepsByte clearReplay p (imageUnwritable caller p inside)).trans (beforeImage p inside)
  have keeping := completeClearByte start.ready
  have place : FinalExtraPlacement (base + 496#64) rights chosen :=
    ⟨start.args, start.call, start.subcall, start.reset,
      fun i h => clearPlacement start.ready ⟨i, h⟩ (clearText start.ready i (by omega))⟩
  exact ⟨place, clearText start.ready 14 (by decide), finish.1, finish.2.2.1.trans start.context,
    finish.2.2.2.2.1.trans start.buffer, finish.2.2.2.1.trans start.output, finish.2.2.2.2.2.trans start.stack,
    finish.2.1, image, fun p gaps => extraClearPreserved caller long p gaps start.buffer keeping,
    extraClearCount caller long start.buffer keeping, start.ready, start.buffer, start.memory⟩

end Crypto.SHA512Blocks.X86_64.Caller
