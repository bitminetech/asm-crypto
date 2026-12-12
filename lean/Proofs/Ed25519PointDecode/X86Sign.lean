import Proofs.Ed25519PointDecode.X86FreezeRoot
import Proofs.Ed25519PointDecode.RISCV64SignControl

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.Ed25519.FePow.X86_64 (fieldAt)
open Crypto.X25519.Add (Words B ofLE_words)
open Crypto.X25519.Add.X86_64 (memoryWords)
open EthLib.Base.ByteOrder (ofLE)
open PointEncode (Encoding)

theorem wordsZero {base : Val} {c : Caller base} {s : Cpu} (place : Placement base c s) :
    wordsNonzero s 96 = 0#64 ↔ ofLE (slotValue c s (.local 96)) = 0 := by
  have zero : (⟨0#64, 0#64, 0#64, 0#64⟩ : Words).value = 0 := by decide
  rw [← zero]
  have zl : (BitVec.ofNat 64 (⟨0#64, 0#64, 0#64, 0#64⟩ : Words).value) = 0#64 := by decide
  simp only [slotValue, fieldAt, ofLE_words, wordsValueEq, localAddress_eq place, memoryWords,
    wordsNonzero, fieldWord, BitVec.add_assoc, zl, BitVec.or_eq_zero_iff]
  change ((_ = _ ∧ _) ∧ _) ∧ _ ↔ _ = _
  constructor
  · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩
    exact congrArg₂ (fun lo tail => Words.mk lo tail.1 tail.2.1 tail.2.2) a
      (congrArg₂ Prod.mk b (congrArg₂ Prod.mk c d))
  · intro h
    exact ⟨⟨⟨congrArg Words.low h, congrArg Words.midLow h⟩, congrArg Words.midHigh h⟩, congrArg Words.high h⟩

theorem fieldParity {base : Val} {c : Caller base} {s : Cpu} (place : Placement base c s) :
    (fieldWord s 96 &&& 1#64).toNat = ofLE (slotValue c s (.local 96)) % 2 := by
  simp only [slotValue, fieldAt, ofLE_words, localAddress_eq place, memoryWords, Words.value, B, Nat.reducePow,
    fieldWord]
  change (s.mem.readSize .q (s.regs.get .rsp + 96#64) &&& 1#64).toNat = _
  have low (w : Val) : (w &&& 1#64).toNat = w.toNat % 2 := by
    have same : w &&& 1#64 = (w.setWidth 1).zeroExtend 64 := by bv_kernel
    rw [same]
    simp [BitVec.toNat_setWidth]
    omega
  rw [low]
  omega

def signPC : Option Bool → Val
  | none => 1031#64
  | some false => 907#64
  | some true => 863#64

def signControlParts (bit : Nat) (x : Encoding) : List Part :=
  [.control .nonzero] ++ (if ofLE x = 0 then [.control .negzero] else []) ++
    if ofLE x = 0 ∧ bit = 1 then [] else [.control .parity]

def signParts (bit : Nat) (x : Encoding) : List Part :=
  signControlParts bit x ++ if RISCV64.chooseSign bit x = some true then
    [.field ⟨20, by decide⟩ false, .field ⟨21, by decide⟩ false] else []

structure SignBranch {base : Val} (c : Caller base) (s out : Cpu) (events : List Event)
    (choice : Option Bool) (parts : List Part) : Prop where
  path : NativePath base c.clipped s events out
  observed : PublicTrace c parts events
  bound : events.length ≤ 11
  placement : Placement base c out
  pc : out.rip = base + signPC choice
  memory : out.mem = s.mem

private theorem bodyTarget {base : Val} (c : Caller base) {s : Cpu} {site off : Nat}
    (pc : s.rip = base + BitVec.ofNat 64 site) (fit : site + off < Crypto.Keccak256.byteLength instructions) :
    canonical (s.rip + BitVec.ofNat 64 off) = true := by
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  simpa [Routine.address, Routine.offset] using c.codeCanonical .decode (site + off) fit

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem runSignControl {base : Val} {c : Caller base} {s : Cpu} {x : Encoding} {bit : Nat}
    (placement : Placement base c s) (pc : s.rip = base + 819#64)
    (root : slotValue c s (.local 96) = x) (sign : (s.regs.get .rbp).toNat = bit) (binary : bit ≤ 1) :
    ∃ out events, SignBranch c s out events (RISCV64.chooseSign bit x) (signControlParts bit x) := by
  have zero : wordsNonzero s 96 = 0#64 ↔ ofLE x = 0 := by
    rw [← root]
    exact wordsZero placement
  have signZero : s.regs.get .rbp = 0#64 ↔ bit = 0 := by
    constructor
    · intro h
      rw [← sign, h]
      rfl
    · intro h
      apply BitVec.eq_of_toNat_eq
      exact sign.trans h
  let nz := run nonzeroCheck s
  have targetNZ : canonical (s.rip + 31#64) = true := bodyTarget c pc (by decide +kernel)
  obtain ⟨nzPC, nzMem, nzLive, nzSP, nzOut, nzSign, _⟩ := nonzeroCheck_effect s placement.live targetNZ
  obtain ⟨a, front, frontCount, observedA⟩ := ControlFragment.runBody .nonzero (by decide) placement pc nzLive
  have aTrace := PublicTrace.single (PublicPart.controlObserved .nonzero placement pc nzLive observedA)
  have nzPlace : Placement base c nz := placement.follow front nzSP nzOut nzLive
  have parity {q : Cpu} (qp : Placement base c q) (qpc : q.rip = base + 850#64)
      (mem : q.mem = s.mem) (bitSame : q.regs.get .rbp = s.regs.get .rbp) :
      ∃ t seen, NativePath base c.clipped q seen t ∧ seen.length = 4 ∧ PublicTrace c [.control .parity] seen ∧ Placement base c t ∧ t.mem = s.mem ∧
        t.rip = base + (if ofLE x % 2 = bit then 907#64 else 863#64) := by
    have condition : (fieldWord q 96 &&& 1#64) = q.regs.get .rbp ↔ ofLE x % 2 = bit := by
      have lhs := fieldParity qp
      rw [slotValue_memory c mem, root] at lhs
      have rhs := congrArg BitVec.toNat bitSame
      rw [sign] at rhs
      constructor
      · intro eq
        exact lhs.symm.trans ((congrArg BitVec.toNat eq).trans rhs)
      · intro eq
        exact BitVec.eq_of_toNat_eq (lhs.trans (eq.trans rhs.symm))
    have target : canonical (q.rip + 57#64) = true := bodyTarget c qpc (by decide +kernel)
    obtain ⟨outPC, outMem, active, stack, output, _, _⟩ := parityCheck_effect q qp.live target
    obtain ⟨a, path, count, observed⟩ := ControlFragment.runBody .parity (by decide) qp qpc active
    refine ⟨_, a, path, count, .single (.controlObserved .parity qp qpc active observed), qp.follow path stack output active, outMem.trans mem, ?_⟩
    change (run parityCheck q).rip = _
    rw [outPC, qpc]
    by_cases eq : ofLE x % 2 = bit
    · rw [if_pos (condition.mpr eq), if_pos eq, BitVec.add_assoc]
      rfl
    · rw [if_neg (fun h => eq (condition.mp h)), if_neg eq, BitVec.add_assoc]
      rfl
  have success {q : Cpu} {events : List Event} {parts : List Part} (before : NativePath base c.clipped s events q) (count : events.length ≤ 7)
      (beforeTrace : PublicTrace c parts events)
      (shape : parts ++ [.control .parity] = signControlParts bit x)
      (qp : Placement base c q) (qpc : q.rip = base + 850#64) (mem : q.mem = s.mem)
      (bitSame : q.regs.get .rbp = s.regs.get .rbp) (good : ¬(ofLE x = 0 ∧ bit = 1)) :
      ∃ out seen, SignBranch c s out seen (RISCV64.chooseSign bit x) (signControlParts bit x) := by
    obtain ⟨out, after, replay, afterCount, afterTrace, place, stable, endPC⟩ := parity qp qpc mem bitSame
    refine ⟨out, _, ⟨before.append replay, shape ▸ beforeTrace.append afterTrace, by rw [List.length_append, afterCount]; omega, place, ?_, stable⟩⟩
    rw [endPC, RISCV64.chooseSign, if_neg good]
    split <;> rfl
  change a.length = 5 at frontCount
  by_cases isZero : ofLE x = 0
  · have site : nz.rip = base + 841#64 := by
      rw [nzPC, pc, if_neg (not_not_intro (zero.mpr isZero)), BitVec.add_assoc]
      rfl
    have target : canonical (nz.rip + 190#64) = true := bodyTarget c site (by decide +kernel)
    let nzSignState := run negativeZero nz
    obtain ⟨outPC, outMem, outLive, outRegs⟩ := negativeZero_effect nz nzPlace.live target
    obtain ⟨b, edge, edgeCount, observedB⟩ := ControlFragment.runBody .negzero (by decide) nzPlace site outLive
    have abTrace := aTrace.append (PublicTrace.single (PublicPart.controlObserved .negzero nzPlace site outLive observedB))
    change b.length = 2 at edgeCount
    have place : Placement base c nzSignState := nzPlace.follow edge
      (congrArg (fun r : Regs => r.get .rsp) outRegs) (congrArg (fun r : Regs => r.get .rbx) outRegs) outLive
    have unchanged : nzSignState.regs.get .rbp = s.regs.get .rbp :=
      (congrArg (fun r : Regs => r.get .rbp) outRegs).trans nzSign
    by_cases low : bit = 0
    · have cont : nzSignState.rip = base + 850#64 := by
        rw [outPC, site, nzSign, if_neg (not_not_intro (signZero.mpr low)), BitVec.add_assoc]
        rfl
      exact success (front.append edge) (by rw [List.length_append, frontCount, edgeCount]) abTrace
        (by simp [signControlParts, isZero, low]) place cont (outMem.trans nzMem) unchanged (by omega)
    · have one : bit = 1 := by omega
      have endPC : nzSignState.rip = base + 1031#64 := by
        rw [outPC, site, nzSign, if_pos (fun h => low (signZero.mp h)), BitVec.add_assoc]
        rfl
      exact ⟨nzSignState, _, ⟨front.append edge, by simpa [signControlParts, isZero, one] using abTrace, by rw [List.length_append, frontCount, edgeCount]; decide, place, by rw [endPC, RISCV64.chooseSign, if_pos ⟨isZero, one⟩]; rfl,
        outMem.trans nzMem⟩⟩
  · have site : nz.rip = base + 850#64 := by
      rw [nzPC, pc, if_pos (fun h => isZero (zero.mp h)), BitVec.add_assoc]
      rfl
    exact success front (by omega) aTrace (by simp [signControlParts, isZero]) nzPlace site nzMem nzSign (fun good => isZero good.1)

structure Signed {base : Val} (c : Caller base) (s out : Cpu) (events : List Event)
    (ordinate : Encoding) (result : Option Encoding) (parts : List Part) : Prop where
  path : NativePath base c.clipped s events out
  observed : PublicTrace c parts events
  bound : events.length ≤ 2 * (childInstructionBound + 8) + 11
  placement : Placement base c out
  pc : match result with
    | none => out.rip = base + 1031#64
    | some x => out.rip = base + 907#64 ∧ slotValue c out (.local 96) = x
  ordinate : slotValue c out (.local 0) = ordinate
  memory : ∀ p, ¬(workSlice c 0 592).Contains p →
    out.mem.read p = s.mem.read p

attribute [local irreducible] PointDecode.freeze PointDecode.sub in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem runSign {base : Val} {c : Caller base} {s : Cpu} {x y : Encoding} {bit : Nat}
    (placement : Placement base c s) (pc : s.rip = base + 819#64)
    (root : slotValue c s (.local 96) = x) (yBytes : slotValue c s (.local 0) = y)
    (zero : slotValue c s (.local 288) = PointDecode.zero)
    (bounded : ofLE (slotValue c s (.literal exponentOffset)) < 2^255)
    (sign : (s.regs.get .rbp).toNat = bit) (binary : bit ≤ 1) :
    ∃ out events, Signed c s out events y (signCalls bit x) (signParts bit x) := by
  obtain ⟨branched, checks, front⟩ := runSignControl placement pc root sign binary
  have y' := (slotValue_memory c front.memory (.local 0)).trans yBytes
  rw [← RISCV64.chooseSign_reference]
  cases choose : RISCV64.chooseSign bit x with
  | none =>
    exact ⟨branched, checks, ⟨front.path, by simpa [signParts, choose] using front.observed, by have h := front.bound; omega, front.placement, by simpa [choose, signPC] using front.pc, y',
      fun p _ => congrArg (fun m : Mem => m.read p) front.memory⟩⟩
  | some how =>
    cases how with
    | false =>
      exact ⟨branched, checks, ⟨front.path, by simpa [signParts, choose] using front.observed, by have h := front.bound; omega, front.placement,
        ⟨by simpa [choose, signPC] using front.pc, (slotValue_memory c front.memory (.local 96)).trans root⟩,
        y', fun p _ => congrArg (fun m : Mem => m.read p) front.memory⟩⟩
    | true =>
      let i : Fin fieldStages.size := ⟨20, by decide⟩
      let j : Fin fieldStages.size := ⟨21, by decide⟩
      have branch : branched.rip = base + 863#64 := by simpa [choose, signPC] using front.pc
      have exp : ofLE (slotValue c branched (.literal exponentOffset)) < 2^255 := by
        rwa [slotValue_memory c front.memory]
      obtain ⟨negated, subSeen, subStep⟩ := executeStage i front.placement branch false
        (by intro h; change 20 = 19 at h; omega) exp
      have exp2 : ofLE (slotValue c negated (.literal exponentOffset)) < 2^255 := by
        rwa [subStep.keepsSlot (.literal exponentOffset) (by decide) rfl (by decide)]
      obtain ⟨out, frSeen, frStep⟩ := executeStage j subStep.placement subStep.pc false
        (by intro h; change 21 = 19 at h; omega) exp2
      have subBytes := subStep.value
      change slotValue c negated (.local 160) = sub (slotValue c branched (.local 288)) (slotValue c branched (.local 96)) at subBytes
      rw [slotValue_memory c front.memory, slotValue_memory c front.memory, root, zero] at subBytes
      have signed := frStep.value
      change slotValue c out (.local 96) = freeze (slotValue c negated (.local 160)) at signed
      rw [subBytes] at signed
      have keepY := (frStep.keepsSlot (.local 0) (by decide) rfl (by decide)).trans
        ((subStep.keepsSlot (.local 0) (by decide) rfl (by decide)).trans y')
      refine ⟨out, _, ⟨(front.path.append subStep.path).append frStep.path, ?_, ?_, frStep.placement,
        ⟨frStep.pc, signed⟩, keepY, ?_⟩⟩
      · have sub := PublicTrace.single (PublicPart.fixedField i (by decide) branch subStep)
        have freeze := PublicTrace.single (PublicPart.fixedField j (by decide) subStep.pc frStep)
        simpa [signParts, choose, List.append_assoc] using (front.observed.append sub).append freeze
      · have fst := front.bound
        have snd := subStep.bound
        have third := frStep.bound
        simp only [List.length_append]
        omega
      · intro p work
        exact (frStep.keepsProtected work (by intro bad; cases bad)).trans ((subStep.keepsProtected work (by intro bad; cases bad)).trans
          (congrArg (fun m : Mem => m.read p) front.memory))

end Crypto.Ed25519.PointDecode.X86_64
