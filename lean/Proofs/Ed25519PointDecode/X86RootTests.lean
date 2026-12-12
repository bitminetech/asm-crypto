import Proofs.Ed25519PointDecode.X86PublicParts
import Proofs.Ed25519PointDecode.X86Prefix
import Proofs.Ed25519PointDecode.X86BodyGrants

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.Ed25519.FePow.X86_64 (fieldAt)
open Crypto.X25519.Add (Words B ofLE_words)
open Crypto.X25519.Add.X86_64 (memoryWords)
open EthLib.Base.ByteOrder (ofLE)
open PointEncode (Encoding)

theorem Placement.follow {base : Val} {c : Caller base} {s t : Cpu} {events : List Event}
    (place : Placement base c s) (path : NativePath base c.clipped s events t)
    (stack : t.regs.get .rsp = s.regs.get .rsp) (output : t.regs.get .rbx = s.regs.get .rbx)
    (live : t.ms = none) : Placement base c t :=
  ⟨stack.trans place.stack, output.trans place.output, live, fun r => path.keepsImage r (place.images r)⟩

theorem slotValue_memory {base : Val} (c : Caller base) {s t : Cpu} (mem : t.mem = s.mem) (slot : Slot) :
    slotValue c t slot = slotValue c s slot := by
  unfold slotValue fieldAt memoryWords
  rw [mem]

theorem localAddress_eq {base : Val} {c : Caller base} {s : Cpu} (place : Placement base c s) (off : Nat) :
    ((Slot.local off).area c).base = s.regs.get .rsp + BitVec.ofNat 64 off := by
  change (storage c.cpu).base + BitVec.ofNat 64 (240 + off) = _
  rw [place.stack, frameBase_eq, BitVec.ofNat_add, BitVec.add_assoc]

theorem wordsValueEq (a b : Words) : a.value = b.value ↔ a = b := by
  constructor
  · intro h
    obtain ⟨a0, a1, a2, a3⟩ := a
    obtain ⟨b0, b1, b2, b3⟩ := b
    have a0b := a0.isLt
    have a1b := a1.isLt
    have a2b := a2.isLt
    have a3b := a3.isLt
    have b0b := b0.isLt
    have b1b := b1.isLt
    have b2b := b2.isLt
    have b3b := b3.isLt
    simp only [Words.value, B, Nat.reducePow] at h
    congr 1 <;> apply BitVec.eq_of_toNat_eq <;> omega
  · rintro rfl
    rfl

theorem wordsCompare {base : Val} {c : Caller base} {s : Cpu} (place : Placement base c s) (a b : Nat) :
    wordsDiffer s (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = 0#64 ↔
      ofLE (slotValue c s (.local a)) = ofLE (slotValue c s (.local b)) := by
  simp only [slotValue, fieldAt, ofLE_words, wordsValueEq, localAddress_eq place, memoryWords,
    wordsDiffer, fieldWord, BitVec.add_assoc, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]
  constructor
  · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩
    rw [a, b, c, d]
  · intro h
    exact ⟨⟨⟨congrArg Words.low h, congrArg Words.midLow h⟩, congrArg Words.midHigh h⟩, congrArg Words.high h⟩

def rootTestParts (y : Encoding) : List Part :=
  [.control .select, .control .first] ++
    if ofLE (RISCV64.testValue y) = ofLE (RISCV64.positiveValue y) then [] else [.control .second]

structure Compared {base : Val} (c : Caller base) (s out : Cpu) (events : List Event) (y : Encoding) : Prop where
  replay : NativePath base c.clipped s events out
  observed : PublicTrace c (rootTestParts y) events
  bound : events.length ≤ 25
  place : Placement base c out
  unchanged : out.mem = s.mem
  sign : out.regs.get .rbp = s.regs.get .rbp
  selected : LiteralSelected out c false
  resume : out.rip = base + (match RISCV64.selectedRoot y with
    | none => 1031#64
    | some (false, _) => 806#64
    | some (true, _) => 773#64)

attribute [local irreducible] PointDecode.mul PointDecode.freeze RISCV64.testValue
  RISCV64.positiveValue RISCV64.negativeValue candidateCalls in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem rootComparisons {base : Val} {c : Caller base} {s : Cpu} {y : Encoding}
    (placement : Placement base c s) (pc : s.rip = base + 614#64) (values : CandidateValues c s y) :
    ∃ out events, Compared c s out events y := by
  let select := run [selectRoot 32 5] s
  obtain ⟨selPC, selMem, selLive, selSP, selOut, selSign, selRoot⟩ := selectRoot_effect s placement.live 32 5
  obtain ⟨a, first, aLen, obsA⟩ := ControlFragment.runBody .select (by decide) placement pc selLive
  have p1 : Placement base c select := placement.follow first selSP selOut selLive
  have here1 : select.rip = base + 619#64 := by rw [selPC, pc, BitVec.add_assoc]; rfl
  have target1 : canonical (select.rip + 187#64) = true := by
    rw [here1, BitVec.add_assoc]
    simpa [Routine.address, Routine.offset] using c.codeCanonical .decode 806 (by decide +kernel)
  have selectRoot' : LiteralSelected select c false := by
    unfold LiteralSelected
    rw [localAddress_eq placement]
    exact selRoot
  let check1 := run firstCheck select
  obtain ⟨cmpPC, cmpMem, cmpLive, cmpSP, cmpOut, cmpSign, cmpRoot⟩ := firstCheck_effect select p1.live target1
  obtain ⟨b, path1, bLen, obsB⟩ := ControlFragment.runBody .first (by decide) p1 here1 cmpLive
  have observation := (PublicTrace.single (PublicPart.controlObserved .select placement pc selLive obsA)).append
    (PublicTrace.single (PublicPart.controlObserved .first p1 here1 cmpLive obsB))
  have p2 : Placement base c check1 := p1.follow path1 cmpSP cmpOut cmpLive
  have compare1 : wordsDiffer select 224 128 = 0#64 ↔ ofLE (RISCV64.testValue y) = ofLE (RISCV64.positiveValue y) := by
    have stable : select.mem = s.mem := selMem
    refine (wordsCompare p1 224 128).trans ?_
    rw [slotValue_memory c stable, slotValue_memory c stable, values.test, values.positive]
  by_cases eq1 : ofLE (RISCV64.testValue y) = ofLE (RISCV64.positiveValue y)
  · have exit : check1.rip = base + 806#64 := by
      rw [cmpPC, here1, if_pos (compare1.mpr eq1), BitVec.add_assoc]
      rfl
    refine ⟨check1, _, ⟨first.append path1, ?_, ?_, p2, cmpMem.trans selMem, cmpSign.trans selSign,
      ?_, ?_⟩⟩
    · simpa only [rootTestParts, if_pos eq1, List.append_nil] using observation
    · rw [List.length_append, aLen, bLen]; decide +kernel
    · exact cmpRoot.trans selectRoot'
    · rw [exit, RISCV64.selectedRoot, if_pos eq1]
  · have here2 : check1.rip = base + 694#64 := by
      rw [cmpPC, here1, if_neg (fun same => eq1 (compare1.mp same)), BitVec.add_assoc]
      rfl
    have target2 : canonical (check1.rip + 337#64) = true := by
      rw [here2, BitVec.add_assoc]
      simpa [Routine.address, Routine.offset] using c.codeCanonical .decode 1031 (by decide +kernel)
    let check2 := run secondCheck check1
    obtain ⟨nextPC, nextMem, nextLive, nextSP, nextOut, nextSign, nextRoot⟩ := secondCheck_effect check1 p2.live target2
    obtain ⟨d, path2, dLen, obsD⟩ := ControlFragment.runBody .second (by decide) p2 here2 nextLive
    have p3 := p2.follow path2 nextSP nextOut nextLive
    have compare2 : wordsDiffer check1 224 192 = 0#64 ↔ ofLE (RISCV64.testValue y) = ofLE (RISCV64.negativeValue y) := by
      have stable : check1.mem = s.mem := cmpMem.trans selMem
      refine (wordsCompare p2 224 192).trans ?_
      rw [slotValue_memory c stable,
        slotValue_memory c stable, values.test, values.negative]
    refine ⟨check2, _, ⟨(first.append path1).append path2, ?_, ?_, p3, nextMem.trans (cmpMem.trans selMem),
      nextSign.trans (cmpSign.trans selSign), nextRoot.trans (cmpRoot.trans selectRoot'), ?_⟩⟩
    · have extra := PublicTrace.single (PublicPart.controlObserved .second p2 here2 nextLive obsD)
      simpa only [rootTestParts, if_neg eq1] using observation.append extra
    · rw [List.length_append, List.length_append, aLen, bLen, dLen]; decide +kernel
    · rw [nextPC, here2, RISCV64.selectedRoot, if_neg eq1]
      by_cases eq2 : ofLE (RISCV64.testValue y) = ofLE (RISCV64.negativeValue y)
      · rw [if_pos eq2, if_neg (not_not_intro (compare2.mpr eq2)), BitVec.add_assoc]
        rfl
      · rw [if_neg eq2, if_pos (fun same => eq2 (compare2.mp same)), BitVec.add_assoc]
        rfl

end Crypto.Ed25519.PointDecode.X86_64
