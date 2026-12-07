import Proofs.SHA512Blocks.X86OrdinaryFinalBytes
import Proofs.SHA512Blocks.X86OrdinaryWrapperReturn
import Proofs.SHA512Blocks.X86FinalReference

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (State compress initial)
open Crypto.Reference.SHA512Digest (messageBlocks messageBlocks_length firstPadBlock lastPadBlock finalBlocks)
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell caller_region_contains_offset)
open Crypto.X86_64 (byteView)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512OneShot (encodedLength_outside)
open Crypto.SHA512OneShot.X86_64 (finalLength_memory clearMemory)

def ordinaryChain (m : ByteList) : State :=
  (messageBlocks m.bytes.data).foldl (fun h b => compress b h) initial

private theorem chainAddressGaps (s : Cpu) (i j : Fin 8) :
    let p := s.regs.get .rsp - 264#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    128 ≤ (p - (s.regs.get .rsp - 192#64)).toNat ∧
    16 ≤ (p - (s.regs.get .rsp - 192#64 + 112#64)).toNat ∧
    48 ≤ (p - (s.regs.get .rsp - 320#64)).toNat := by
  have cancel (p a b : Val) : p + a - (p + b) = a - b := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      p + a = a + p := by ac_rfl
      _ = (a - b + b) + p := by rw [BitVec.sub_add_cancel]
      _ = (a - b) + (p + b) := by ac_rfl
  simp only [BitVec.sub_eq_add_neg (s.regs.get .rsp), BitVec.add_assoc, cancel]
  revert i j
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2400000 in
theorem ordinaryAfterBlocksChain {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (i : Fin 8) :
    (afterBlocks (updateEntry s)).mem.readSize .q (s.regs.get .rsp - 264#64 + BitVec.ofNat 64 (8 * i.val)) =
      (ordinaryChain m).words.get i := by
  let up := updateEntry s
  let core := compressorEntry up
  let out := afterBlocks up
  let addr := s.regs.get .rsp - 264#64 + BitVec.ofNat 64 (8 * i.val)
  by_cases empty : blockCount up = 0#64
  · have noRun : out = noBlocks up := if_pos empty
    have zero : m.bytes.size / 128 = 0 := (logicalCountSize caller).symm.trans (congrArg BitVec.toNat empty)
    have nil : messageBlocks m.bytes.data = [] := List.length_eq_zero_iff.mp ((messageBlocks_length _).trans zero)
    have initWord := initializedIV caller i
    have first : (initialized s).mem.readSize .q addr = (ordinaryChain m).words.get i := by
      rw [ordinaryChain, nil]
      exact initWord.trans ((show ∀ i : Fin 8, Crypto.Reference.sha512InitialWord i = initial.words.get i from
        by decide +kernel) i)
    have kept : out.mem.readSize .q addr = (initialized s).mem.readSize .q addr := by
      apply Mem.readN_congr _ _ _ 8
      intro j fit
      let p := addr + BitVec.ofNat 64 j
      obtain ⟨_, _, saves, link, count⟩ := ivSlotDeltas (s.regs.get .rsp) i ⟨j, fit⟩
      have gate := (ordinaryUpdateGate caller).memory
      exact (congrArg (fun t : Cpu => t.mem.read p) noRun).trans
        ((congrArg (fun mem : Mem => mem.read p) gate).trans
          ((descriptorKeepsByte caller p count).trans (savedKeepsInitialized caller p saves link)))
    exact kept.trans first
  · have yes : out = returned (blockCount up).toNat core := if_neg empty
    have ctx : hashAddress core = s.regs.get .rsp - 264#64 := (ordinaryBlockDispatch caller empty).context
    have loaded := ordinaryBlockPrefix caller empty i
    exact ((congrArg (fun t : Cpu => t.mem.readSize .q addr) yes).trans
      (congrArg (fun p : Val => (returned (blockCount up).toNat core).mem.readSize .q
        (p + BitVec.ofNat 64 (8 * i.val))) ctx).symm).trans loaded

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem ordinarySelectedChain {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (i : Fin 8) :
    (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)).mem.readSize .q
        (s.regs.get .rsp - 264#64 + BitVec.ofNat 64 (8 * i.val)) = (ordinaryChain m).words.get i := by
  let n := ordinaryLength m
  let ready := arbitraryUpdated s n
  let site := arbitraryFinalSite s n
  let reached := arbitraryFinalEntry s n
  let chosen := selected reached n
  let before := afterBlocks (updateEntry s)
  let start := tailCopyStart before
  let t := tailLength m
  let copied := tailCopied before t
  let addr := s.regs.get .rsp - 264#64 + BitVec.ofNat 64 (8 * i.val)
  have tEq : ready = tailReturned before t := congrArg (tailReturned before) (ordinaryTailLength caller)
  have dispatch := ordinaryFinalDispatch caller
  have call := seedCall_replays Crypto.SHA512CallerRebindImage.X86_64.entry base
    (logicalAuthority base s m extent) site 48 443#64 (by decide) wrapperDispatches.2.2 dispatch.call
  have loc : site.regs.get .rsp - 8#64 = s.regs.get .rsp - 272#64 := call.stack.symm.trans dispatch.stack
  have launched : reached.mem = site.mem.writeSize .q (site.regs.get .rsp - 8#64) (site.rip + 5#64) :=
    (call_operands site 443#64 dispatch.call.live dispatch.call.canonical).2.2.2.2.2
  have updated := ordinaryUpdateReturn caller
  have live := (congrArg Cpu.ms tEq).trans updated.live
  have argMem : site.mem = ready.mem := (finalArgsView ready live).2.2.1
  have setup := ordinaryTailSetup caller
  have copy := tailCopyPrefix_effect start setup.input t (Nat.le_refl _)
  have drag := copyTest_effect (seedCopyPrefix start t) copy.live (by rw [copy.pc]; exact setup.input.exit)
  have digestChain := ordinaryAfterBlocksChain caller i
  refine Eq.trans ?_ digestChain
  apply Mem.readN_congr _ _ _ 8
  intro j fit
  let p := addr + BitVec.ofNat 64 j
  let k : Fin 8 := ⟨j, fit⟩
  have gaps := chainAddressGaps s i k
  have linkGap := (ivSlotDeltas (s.regs.get .rsp) i k).2.2.2.1
  have prep := ordinarySelectedKeepsByte caller p gaps.2.2 gaps.1
  have entering := (congrArg (fun mem : Mem => mem.read p) launched).trans
    (Crypto.HMACSHA256.X86_64.store64_outside _ _ _ _ ((congrArg (fun q : Val => 8 ≤ (p - q).toNat) loc).mpr linkGap))
  have apart : t ≤ (p - start.regs.get .rdi).toNat :=
    (Nat.le_of_lt setup.input.bounded).trans ((congrArg (fun q : Val => 128 ≤ (p - q).toNat) setup.destination).mpr gaps.1)
  have still := (congrArg (fun mem : Mem => mem.read p) drag.memory).trans ((copy.preserved p apart).trans
    (congrArg (fun mem : Mem => mem.read p) (copyArgumentsMemory before (ordinaryTailEntry caller).live)))
  exact prep.trans (entering.trans ((congrArg (fun mem : Mem => mem.read p) argMem).trans
    ((congrArg (fun u : Cpu => u.mem.read p) tEq).trans ((congrArg (fun mem : Mem => mem.read p) updated.memory).trans still))))

private theorem hash_of_words (core : Cpu) (ptr : Val) (expected : State)
    (address : hashAddress core = ptr)
    (word : ∀ i : Fin 8, core.mem.readSize .q (ptr + BitVec.ofNat 64 (8 * i.val)) = expected.words.get i) :
    inputHash core = expected := by
  have eq (i : Fin 8) : (inputHash core).words.get i = expected.words.get i := by
    have native : (inputHash core).words.get i =
        core.mem.readSize .q (hashAddress core + BitVec.ofNat 64 (8 * i.val)) := by
      fin_cases i <;> rfl
    exact native.trans ((congrArg (fun q : Val => core.mem.readSize .q (q + BitVec.ofNat 64 (8 * i.val)))
      address).trans (word i))
  apply (State.mk.injEq ..).mpr
  exact ⟨eq 0, eq 1, eq 2, eq 3, eq 4, eq 5, eq 6, eq 7⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2300000 in
private theorem extraHash {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (long : 112 ≤ tailLength m) :
    let chosen := selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
    inputHash (digestCore true chosen) = ordinaryChain m := by
  let chosen := selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
  let core := digestCore true chosen
  let ptr := s.regs.get .rsp - 264#64
  have placed := ordinaryExtraDispatch caller long
  have stage := ordinarySelected caller
  apply hash_of_words core ptr _ placed.geometry.state
  intro i
  refine Eq.trans ?_ (ordinarySelectedChain caller i)
  apply Mem.readN_congr _ _ _ 8
  intro j fit
  let k : Fin 8 := ⟨j, fit⟩
  let p := ptr + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j
  have gaps := ivSlotDeltas (s.regs.get .rsp) i k
  exact digestKeepsOther placed stage.live stage.stack p gaps.2.1 gaps.1

private theorem afterExtraChain {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (long : 112 ≤ tailLength m) (i : Fin 8) :
    let chosen := selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
    (extraReturned chosen).mem.readSize .q (s.regs.get .rsp - 264#64 + BitVec.ofNat 64 (8 * i.val)) =
      (compress (firstPadBlock m.bytes.data) (ordinaryChain m)).words.get i := by
  let chosen := selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
  let core := digestCore true chosen
  have placed := ordinaryExtraDispatch caller long
  have call := ordinaryDigestSubcall caller placed (ordinarySelectedImageByte caller)
  have word := call.result.digest i
  change (extraReturned chosen).mem.readSize .q (hashAddress core + BitVec.ofNat 64 (8 * i.val)) =
    ((argumentBlocks (snapshot core 1#64)).foldl (fun h b => compress b h) (inputHash core)).words.get i at word
  have addr : hashAddress core = s.regs.get .rsp - 264#64 := placed.geometry.state
  rw [ordinaryExtraBlockBytes caller long, extraHash caller long] at word
  exact (congrArg (fun q : Val => (extraReturned chosen).mem.readSize .q
    (q + BitVec.ofNat 64 (8 * i.val))) addr).symm.trans word

def beforeLastChain (m : ByteList) : State :=
  if tailLength m < 112 then ordinaryChain m else compress (firstPadBlock m.bytes.data) (ordinaryChain m)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2900000 in
private theorem lengthSiteChain {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (i : Fin 8) :
    let f := arbitraryFinalEntry s (ordinaryLength m)
    (finalLengthSite f (ordinaryLength m)).mem.readSize .q
      (s.regs.get .rsp - 264#64 + BitVec.ofNat 64 (8 * i.val)) = (beforeLastChain m).words.get i := by
  let len := ordinaryLength m
  let f := arbitraryFinalEntry s len
  let chosen := selected f len
  let atLength := finalLengthSite f len
  let ptr := s.regs.get .rsp - 264#64 + BitVec.ofNat 64 (8 * i.val)
  by_cases short : tailLength m < 112
  · have same : atLength = chosen := if_pos ((congrArg (· < 112) (ordinaryTailLength caller)).mpr short)
    exact (congrArg (fun c : Cpu => c.mem.readSize .q ptr) same).trans
      ((ordinarySelectedChain caller i).trans (congrArg (fun v : State => v.words.get i) (if_pos short)).symm)
  · have long := Nat.le_of_not_gt short
    have same : atLength = cleared chosen := if_neg ((congrArg (fun n => ¬n < 112) (ordinaryTailLength caller)).mpr short)
    have skip : (cleared chosen).mem.readSize .q ptr = (extraReturned chosen).mem.readSize .q ptr := by
      apply Mem.readN_congr _ _ _ 8
      intro j fit
      let p := ptr + BitVec.ofNat 64 j
      let k : Fin 8 := ⟨j, fit⟩
      have bound : 112 ≤ (p - (s.regs.get .rsp - 192#64)).toNat :=
        (by decide : 112 ≤ 128).trans (chainAddressGaps s i k).1
      exact extraClearPreservesByte caller long p bound
    exact (congrArg (fun c : Cpu => c.mem.readSize .q ptr) same).trans
      (skip.trans ((afterExtraChain caller long i).trans (congrArg (fun v : State => v.words.get i) (if_neg short)).symm))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem ordinaryLastHash {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    let ready := finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
    inputHash (lastEntry ready) = beforeLastChain m := by
  let len := ordinaryLength m
  let f := arbitraryFinalEntry s len
  let ready := finalLengthSite f len
  let width := lengthWords ready
  let core := lastEntry ready
  let ptr := s.regs.get .rsp - 264#64
  have shown := ordinaryLengthInput caller
  have placed := ordinaryLastDispatch caller
  have count : ready.mem.readSize .q (ready.regs.get .rbx + 64#64) = len :=
    (congrArg (fun ptr => ready.mem.readSize .q (ptr + 64#64)) shown.context).trans shown.count
  have effect := Crypto.SHA512OneShot.X86_64.lengthRead_effect ready shown.live len count
  have live : width.ms = none := (finalLengthStore_effect (finalLengthReady ready) effect.live).live
  have stack := (Crypto.SHA512OneShot.X86_64.length_keepsReg ready shown.live len count .rsp (by decide) (by decide)).trans shown.stack
  have encoded : byteView width.mem = Crypto.SHA512OneShot.encodedLengthMemory
      (byteView ready.mem) (s.regs.get .rsp - 192#64 + 112#64) len :=
    (finalLength_memory ready len shown.live count).trans
    (congrArg (fun q => Crypto.SHA512OneShot.encodedLengthMemory (byteView ready.mem) (q + 112#64) len) shown.buffer)
  apply hash_of_words core ptr _ placed.dispatch.geometry.state
  intro i
  refine Eq.trans ?_ (lengthSiteChain caller i)
  apply Mem.readN_congr _ _ _ 8
  intro j fit
  let k : Fin 8 := ⟨j, fit⟩
  let p := ptr + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j
  have gaps := ivSlotDeltas (s.regs.get .rsp) i k
  have keep := digestKeepsOther placed.dispatch live stack p gaps.2.1 gaps.1
  have widthKept : width.mem.read p = ready.mem.read p := by
    rw [← Crypto.X86_64.byteView_read, ← Crypto.X86_64.byteView_read ready.mem, encoded]
    exact read8_of_cell _ (encodedLength_outside _ _ _ _ (chainAddressGaps s i k).2.1)
  exact keep.trans widthKept

private abbrev ordinaryDigestReady (s : Cpu) (m : ByteList) :=
  finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)

private abbrev ordinaryDigestState (m : ByteList) := compress (lastPadBlock m.bytes.data) (beforeLastChain m)

private theorem digestWordTransport (mem : Mem) (actual expected : Val) (i : Fin 8)
    (same : actual = expected) (blocks : List Crypto.Reference.SHA512Block.Block)
    (chain state : Crypto.Reference.SHA512Block.State) (b : Crypto.Reference.SHA512Block.Block)
    (data : blocks = [b]) (context : chain = state)
    (word : mem.readSize .q expected = ((blocks.foldl (fun h z => compress z h) chain).words.get i)) :
    mem.readSize .q actual = (compress b state).words.get i := by
  subst blocks
  subst chain
  exact (congrArg (mem.readSize .q) same).trans word

private theorem ordinaryNativeDigestAddress {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (j : Fin 8) :
    digestAddress (lastReturned (ordinaryDigestReady s m)) j.val =
      hashAddress (lastEntry (ordinaryDigestReady s m)) + BitVec.ofNat 64 (8 * j.val) :=
  let emitted := ordinaryFinalEmit caller
  let native := ordinaryLastDispatch caller
  congrArg (· + BitVec.ofNat 64 (8 * j.val)) (emitted.state.trans native.dispatch.geometry.state.symm)

private theorem ordinaryNativeDigestWord {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (j : Fin 8) :
    let ready := ordinaryDigestReady s m
    let core := lastEntry ready
    (lastReturned ready).mem.readSize .q (hashAddress core + BitVec.ofNat 64 (8 * j.val)) =
      ((argumentBlocks (snapshot core 1#64)).foldl (fun h b => compress b h) (inputHash core)).words.get j :=
  (ordinaryLastDispatch caller).compression.result.digest j

set_option maxRecDepth 16384 in
private theorem ordinaryDigestWord {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (j : Fin 8) :
    (lastReturned (ordinaryDigestReady s m)).mem.readSize .q (digestAddress (lastReturned (ordinaryDigestReady s m)) j.val) =
      (ordinaryDigestState m).words.get j :=
  digestWordTransport (lastReturned (ordinaryDigestReady s m)).mem
    (digestAddress (lastReturned (ordinaryDigestReady s m)) j.val)
    (hashAddress (lastEntry (ordinaryDigestReady s m)) + BitVec.ofNat 64 (8 * j.val)) j
    (ordinaryNativeDigestAddress caller j)
    (argumentBlocks (snapshot (lastEntry (ordinaryDigestReady s m)) 1#64))
    (inputHash (lastEntry (ordinaryDigestReady s m))) (beforeLastChain m) (lastPadBlock m.bytes.data)
    (ordinaryLastBlockBytes caller) (ordinaryLastHash caller) (ordinaryNativeDigestWord caller j)

private theorem everyEmittedDigestByte (s : Cpu) (before : Crypto.Reference.SHA512Block.State) (p : Val) (i : Fin 64)
    (live : s.ms = none) (target : s.regs.get .rbp = p)
    (separate : ∀ i j : Fin 8, 64 ≤ (digestAddress s i.val + BitVec.ofNat 64 j.val - s.regs.get .rbp).toNat)
    (words : ∀ j : Fin 8, s.mem.readSize .q (digestAddress s j.val) = before.words.get j) :
    (run finalEmitCode s).mem.read (p + BitVec.ofNat 64 i.val) = before.bytes[i.val].toBitVec :=
  (congrArg (fun q : Val => (run finalEmitCode s).mem.read (q + BitVec.ofNat 64 i.val)) target.symm).trans
    (finalEmit_reference s live separate before words i)

set_option maxRecDepth 8192 in
private theorem ordinaryEmittedDigestByte {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (i : Fin 64) :
    (finalEmitted (ordinaryDigestReady s m)).mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) =
      (ordinaryDigestState m).bytes[i.val].toBitVec :=
  let out := ordinaryFinalEmit caller
  everyEmittedDigestByte (lastReturned (ordinaryDigestReady s m)) (ordinaryDigestState m) (s.regs.get .rsi) i
    out.live out.target (ordinaryDigestSourceGap caller) (ordinaryDigestWord caller)

private theorem ordinaryDigestMemory {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    (arbitraryDone s (ordinaryLength m)).mem = (finalEmitted (ordinaryDigestReady s m)).mem :=
  (ordinaryWrapperReturn caller).memory.trans (ordinaryFinalReturn caller).memory

private theorem ordinaryDigest_references (m : ByteList) :
    Crypto.Reference.SHA512Digest.hash m.bytes.data = (ordinaryDigestState m).bytes :=
  Crypto.Reference.SHA512Digest.hash_after_padding m.bytes.data (ordinaryChain m) rfl

private theorem readDigestAfterRestore (after before : Mem) (addr : Val) (i : Fin 64)
    (real expected : Vector UInt8 64) (memory : after = before) (digest : real = expected)
    (byte : before.read addr = real[i.val].toBitVec) : after.read addr = expected[i.val].toBitVec :=
  (congrArg (fun mem : Mem => mem.read addr) memory).trans
    (byte.trans (congrArg (fun v : Vector UInt8 64 => v[i.val].toBitVec) digest))

set_option maxRecDepth 16384 in
theorem ordinaryReferenceBytes {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (i : Fin 64) :
    (arbitraryDone s (ordinaryLength m)).mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) =
      (Crypto.Reference.SHA512Digest.hash m.bytes.data)[i.val].toBitVec :=
  readDigestAfterRestore (arbitraryDone s (ordinaryLength m)).mem (finalEmitted (ordinaryDigestReady s m)).mem
    (s.regs.get .rsi + BitVec.ofNat 64 i.val) i (ordinaryDigestState m).bytes
    (Crypto.Reference.SHA512Digest.hash m.bytes.data) (ordinaryDigestMemory caller)
    (ordinaryDigest_references m).symm (ordinaryEmittedDigestByte caller i)

end Crypto.SHA512Blocks.X86_64.Caller
