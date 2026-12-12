import Proofs.Ed25519PointDecode.RISCV64RootTests
import Proofs.Ed25519PointDecode.RISCV64Initialize

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Addr read64_same)
open Crypto.ARM64.Imported (write64_byte write64_cells_outside bv_add_sub_add_left)
open Crypto.X25519.Add (Words ofLE_words)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.Poly1305.RISCV64 (execute)
open EthLib.Base.ByteOrder (ofLE toLE)
open PointEncode (Encoding)

private theorem loadStoredWord (m : Arm64.Memory) (p v : Addr) :
    (m.write64 p v).read64 p = v := by
  unfold Arm64.Memory.read64
  have digit (i : Fin 8) := write64_byte m p v i
  rw [digit ⟨0, by decide⟩, digit ⟨1, by decide⟩, digit ⟨2, by decide⟩, digit ⟨3, by decide⟩,
    digit ⟨4, by decide⟩, digit ⟨5, by decide⟩, digit ⟨6, by decide⟩, digit ⟨7, by decide⟩]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  repeat first
    | rw [BitVec.getLsbD_append]
    | rw [BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp (config := { decide := true })

private theorem loadElsewhere (m : Arm64.Memory) (p : Addr) (a b : Nat) (v : Addr)
    (apart : ∀ i : Fin 8, 8 ≤
      (BitVec.ofNat 64 b + BitVec.ofNat 64 i.val - BitVec.ofNat 64 a).toNat) :
    (m.write64 (p + BitVec.ofNat 64 a) v).read64 (p + BitVec.ofNat 64 b) =
      m.read64 (p + BitVec.ofNat 64 b) := by
  apply read64_same
  intro i
  apply write64_cells_outside
  rw [BitVec.add_assoc, bv_add_sub_add_left]
  exact apart i

def storeWords (m : Arm64.Memory) (p : Addr) (words : List (Nat × Addr)) : Arm64.Memory :=
  words.foldl (fun mem word => mem.write64 (p + BitVec.ofNat 64 word.1) word.2) m

theorem readStoredWord (m : Arm64.Memory) (p : Addr) (words : List (Nat × Addr))
    (off : Nat) (val : Addr) (present : (off, val) ∈ words)
    (geometry : ∀ pair ∈ words, pair = (off, val) ∨
      ∀ i : Fin 8, 8 ≤ (BitVec.ofNat 64 off + BitVec.ofNat 64 i.val - BitVec.ofNat 64 pair.1).toNat) :
    (storeWords m p words).read64 (p + BitVec.ofNat 64 off) = val := by
  induction words generalizing m with
  | nil => exact False.elim (List.not_mem_nil present)
  | cons word tail ih =>
    change (storeWords (m.write64 (p + BitVec.ofNat 64 word.1) word.2) p tail).read64 _ = _
    have rest pair (h : pair ∈ tail) := geometry pair (List.mem_cons_of_mem _ h)
    by_cases later : (off, val) ∈ tail
    · exact ih _ later rest
    · have current := (List.mem_cons.mp present).resolve_right later
      subst word
      have hold (a : Arm64.Memory) :
          (storeWords a p tail).read64 (p + BitVec.ofNat 64 off) = a.read64 (p + BitVec.ofNat 64 off) := by
        clear ih present geometry
        induction tail generalizing a with
        | nil => rfl
        | cons word tail ih =>
          change (storeWords (a.write64 (p + BitVec.ofNat 64 word.1) word.2) p tail).read64 _ = _
          have different := (rest word List.mem_cons_self).resolve_left
            (fun h => later (h ▸ List.mem_cons_self))
          rw [ih (fun pair h => rest pair (List.mem_cons_of_mem _ h)) (fun h => later (List.mem_cons_of_mem _ h))]
          exact loadElsewhere a p word.1 off word.2 different
      exact (hold _).trans (loadStoredWord _ _ _)

def initWrites : List (Nat × Addr) :=
  [(288, 0), (296, 0), (304, 0), (312, 0), (320, 1), (328, 0), (336, 0), (344, 0)]

set_option maxHeartbeats 1000000 in
theorem initWrites_memory (s : CPU) :
    (execute initConstants s).mem = storeWords s.mem (s.reg 2#5) initWrites := by
  simpa only [storeWords, initWrites, List.foldl_cons, List.foldl_nil] using (initConstants_effect s).2.2.2.2

set_option maxRecDepth 16000 in
theorem initFixedSlots (s : CPU) :
    let t := execute initConstants s
    fieldAt t (localField t 288).base = PointDecode.zero ∧
    fieldAt t (localField t 320).base = PointDecode.one := by
  let t := execute initConstants s
  have stack : t.reg 2#5 = s.reg 2#5 := (initConstants_effect s).2.1
  have size : ∀ pair ∈ initWrites, ∀ other ∈ initWrites, other = pair ∨
      ∀ i : Fin 8, 8 ≤ (BitVec.ofNat 64 pair.1 + BitVec.ofNat 64 i.val - BitVec.ofNat 64 other.1).toNat := by
    simp only [initWrites, List.mem_cons, List.not_mem_nil, or_false]
    intro pair contains other near
    rcases contains with h | h | h | h | h | h | h | h <;>
      rcases near with k | k | k | k | k | k | k | k <;> subst pair <;> subst other <;> decide +kernel
  have loaded (p : Nat) (a : Addr) (item : (p, a) ∈ initWrites) :
      t.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 p) = a := by
    rw [show t.mem = _ from initWrites_memory s]
    exact readStoredWord _ _ _ p a item (size _ item)
  dsimp only
  constructor
  · change fieldAt t (t.reg 2#5 + 288#64) = PointDecode.zero
    rw [stack]
    unfold fieldAt memoryWords
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [loaded 288 0 (by decide), loaded 296 0 (by decide), loaded 304 0 (by decide), loaded 312 0 (by decide)]
    decide +kernel
  · change fieldAt t (t.reg 2#5 + 320#64) = PointDecode.one
    rw [stack]
    unfold fieldAt memoryWords
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [loaded 320 1 (by decide), loaded 328 0 (by decide), loaded 336 0 (by decide), loaded 344 0 (by decide)]
    decide +kernel


private theorem storedOrdinate (s : CPU) :
    let t := execute writeOrdinate s
    fieldAt t (localField t 0).base =
      (⟨s.reg 28#5, s.reg 29#5, s.reg 30#5, s.reg 31#5⟩ : Words).bytes := by
  let t := execute writeOrdinate s
  obtain ⟨_, regs, memory⟩ := writeOrdinate_effect s
  have stack : t.reg 2#5 = s.reg 2#5 := by simp only [t, CPU.reg, regs]
  let p := s.reg 2#5
  let writes : List (Nat × Addr) := [(0, s.reg 28#5), (8, s.reg 29#5), (16, s.reg 30#5), (24, s.reg 31#5)]
  have mem : t.mem = storeWords s.mem p writes := by
    simpa only [t, p, writes, storeWords, List.foldl_cons, List.foldl_nil, BitVec.add_zero] using memory
  have windows : ∀ a : Fin 4, ∀ b : Fin 4, b = a ∨ ∀ i : Fin 8, 8 ≤
      (BitVec.ofNat 64 (a.val * 8) + BitVec.ofNat 64 i.val - BitVec.ofNat 64 (b.val * 8)).toNat := by decide +kernel
  let words : Fin 4 → Addr := ![s.reg 28#5, s.reg 29#5, s.reg 30#5, s.reg 31#5]
  have selected (pair : Nat × Addr) (h : pair ∈ writes) :
      ∃ b : Fin 4, pair = (b.val * 8, words b) := by
    simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  have loaded (a : Fin 4) : t.mem.read64 (p + BitVec.ofNat 64 (a.val * 8)) = words a := by
    rw [mem]
    apply readStoredWord
    · fin_cases a <;> simp [writes, words]
    · intro pair member
      obtain ⟨b, rfl⟩ := selected pair member
      rcases windows a b with rfl | different
      · exact .inl rfl
      · exact .inr different
  change fieldAt t (t.reg 2#5 + 0#64) = _
  rw [BitVec.add_zero, stack]
  unfold fieldAt memoryWords
  have low : t.mem.read64 (s.reg 2#5) = s.reg 28#5 := by simpa [p, words] using loaded 0
  have midLow : t.mem.read64 (s.reg 2#5 + 8) = s.reg 29#5 := loaded 1
  have midHigh : t.mem.read64 (s.reg 2#5 + 16) = s.reg 30#5 := loaded 2
  have high : t.mem.read64 (s.reg 2#5 + 24) = s.reg 31#5 := loaded 3
  rw [low, midLow, midHigh, high]

theorem preparedSlotValue (s : CPU) :
    fieldAt (preparedInput s) (localField (preparedInput s) 0).base =
      toLE 32 (canonicalInteger s % 2^255) := by
  have localBytes := storedOrdinate (execute readInput s)
  change fieldAt (preparedInput s) (localField (preparedInput s) 0).base = _ at localBytes
  apply exactFieldBytes
  rw [localBytes, ofLE_words, ofLE_bytes _ (by omega)]
  have registers (r : BitVec 5) :
      (preparedInput s).reg r = (execute readInput s).reg r := by
    simp only [preparedInput, CPU.reg, (writeOrdinate_effect (execute readInput s)).2.1]
  rw [← (preparedInput_value s).2.2]
  simp only [guardedOrdinate, registers, Words.value, Crypto.X25519.Add.B, assemble]
  rfl


private theorem initWrites_keepWord (m : Arm64.Memory) (sp : Addr) (off : Fin 4) :
    (storeWords m sp initWrites).read64 (sp + BitVec.ofNat 64 (off.val * 8)) =
      m.read64 (sp + BitVec.ofNat 64 (off.val * 8)) := by
  have geometry : ∀ pair ∈ initWrites, ∀ i : Fin 8, 8 ≤
      (BitVec.ofNat 64 (off.val * 8) + BitVec.ofNat 64 i.val - BitVec.ofNat 64 pair.1).toNat := by
    fin_cases off <;>
      simp only [initWrites, List.mem_cons, List.not_mem_nil, or_false] <;>
      intro pair hit <;>
      rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  generalize initWrites = writes at geometry ⊢
  induction writes generalizing m with
  | nil => rfl
  | cons word rest ih =>
    change (storeWords (m.write64 (sp + BitVec.ofNat 64 word.1) word.2) sp rest).read64 _ = _
    rw [ih _ (fun pair h => geometry pair (List.mem_cons_of_mem _ h))]
    exact loadElsewhere m sp _ _ _ (geometry word List.mem_cons_self)

theorem initKeepsOrdinate (s : CPU) :
    let t := execute initConstants s
    fieldAt t (localField t 0).base = fieldAt s (localField s 0).base := by
  let t := execute initConstants s
  dsimp only
  change fieldAt t (t.reg 2#5 + 0#64) = fieldAt s (s.reg 2#5 + 0#64)
  rw [show t.reg 2#5 = s.reg 2#5 from (initConstants_effect s).2.1, BitVec.add_zero]
  unfold fieldAt memoryWords
  rw [show t.mem = _ from initWrites_memory s]
  have a : (storeWords s.mem (s.reg 2#5) initWrites).read64 (s.reg 2#5) = s.mem.read64 (s.reg 2#5) := by
    simpa only [Fin.val_zero, Nat.zero_mul, BitVec.add_zero] using
      initWrites_keepWord s.mem (s.reg 2#5) 0
  have b : (storeWords s.mem (s.reg 2#5) initWrites).read64 (s.reg 2#5 + 8) = s.mem.read64 (s.reg 2#5 + 8) :=
    initWrites_keepWord s.mem (s.reg 2#5) 1
  have c : (storeWords s.mem (s.reg 2#5) initWrites).read64 (s.reg 2#5 + 16) = s.mem.read64 (s.reg 2#5 + 16) :=
    initWrites_keepWord s.mem (s.reg 2#5) 2
  have d : (storeWords s.mem (s.reg 2#5) initWrites).read64 (s.reg 2#5 + 24) = s.mem.read64 (s.reg 2#5 + 24) :=
    initWrites_keepWord s.mem (s.reg 2#5) 3
  rw [a, b, c, d]


open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Poly1305.RISCV64 (dataEvents)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace observePolyCode observePolyCode_length)

def initializedEntry (s : CPU) : CPU :=
  execute initConstants (runRange (preparedInput (savedFrame s)))

theorem initializedEntry_fields (s : CPU) :
    let t := initializedEntry s
    fieldAt t (localField t 0).base = toLE 32 (canonicalInteger (savedFrame s) % 2^255) ∧
    fieldAt t (localField t 288).base = PointDecode.zero ∧
    fieldAt t (localField t 320).base = PointDecode.one := by
  let prepared := preparedInput (savedFrame s)
  let checked := runRange prepared
  have masked := (preparedInput_value (savedFrame s)).2.1
  have same : fieldAt checked (localField checked 0).base = fieldAt prepared (localField prepared 0).base := by
    obtain ⟨_, memory, stack⟩ := runRange_effect prepared masked
    simp only [localField, show checked.reg 2#5 = _ from stack, fieldAt_memory (show checked.mem = _ from memory)]
  exact ⟨(initKeepsOrdinate checked).trans (same.trans (preparedSlotValue (savedFrame s))), initFixedSlots checked⟩

set_option maxRecDepth 16000 in
theorem originalInitSail {base : Addr} {root : BorrowScope} {s : CPU}
    (c : RangeInvocation base root s)
    (validEncoding : canonicalInteger s % 2^255 < PointEncode.prime)
    (data : let checked := runRange (preparedInput (savedFrame s))
      ∀ a ∈ dataEvents initConstants checked, a.permitted checked.mem = true ∧ RAMWindow a.span.1 a.span.2) :
    ∃ events, BorrowedSailTrace root.protected s events (initializedEntry s) ∧ events.length ≤ 96 ∧
      (initializedEntry s).pc = base + 106#64 ∧
      (initializedEntry s).reg 2#5 = (frameArea s).base ∧
      fieldAt (initializedEntry s) (localField (initializedEntry s) 0).base =
        toLE 32 (canonicalInteger s % 2^255) ∧
      fieldAt (initializedEntry s) (localField (initializedEntry s) 288).base = PointDecode.zero ∧
      fieldAt (initializedEntry s) (localField (initializedEntry s) 320).base = PointDecode.one ∧
      PublicTrace base s ([.control .entry] ++ originalGuard s ++ [.control .initialize]) events := by
  let prepared := preparedInput (savedFrame s)
  let checked := runRange prepared
  have entry := entrySailPath c.code c.pc (c.pc.symm ▸ c.even) c.permissions c.entryData
  dsimp only at entry
  rw [entryPrepared] at entry
  have atGuard : prepared.pc = base + 64#64 := by
    have p := (preparedInput_value (savedFrame s)).1
    change prepared.pc = (savedFrame s).pc + 36#64 at p
    rw [p, show (savedFrame s).pc = _ from (Crypto.Poly1305.RISCV64.caller_enter_execution s 352).2.1, c.pc,
      BitVec.add_assoc]
    rfl
  obtain ⟨guardEvents, guarded, guardCount, guardObserved⟩ := guardSailPath (c.code.native entry) atGuard c.even
    (c.permissions.preserved entry.permissions) (preparedStack s)
  have frontPath := entry.append guarded
  have effects := rangeFromEntry_effect s c.frameFits c.inputFits c.frameInput
  have atInit : checked.pc = base + 88#64 := by
    have p := effects.2.1
    change checked.pc = _ at p
    rw [p, if_neg (Nat.not_le_of_lt validEncoding), c.pc]
  have initialized := initConstantsSail (c.code.native frontPath) atInit
    (evenSite c.even (by decide) atInit) (c.permissions.preserved frontPath.permissions) data
  have final := initConstants_effect checked
  have site : (initializedEntry s).pc = base + 106#64 := by
    change (execute initConstants checked).pc = _
    rw [final.1, atInit, BitVec.add_assoc]
    rfl
  have slots := initializedEntry_fields s
  rw [savedFrame_integer c.frameFits c.inputFits c.frameInput] at slots
  refine ⟨_, frontPath.append initialized, ?_, site, final.2.1.trans effects.2.2.2, slots.1, slots.2.1, slots.2.2, ?_⟩
  swap
  · have initObserved := PublicTrace.single
      (PublicPart.localControl .initialize (by decide) (by decide) atInit
        (show checked.reg 2#5 = localStack s from effects.2.2.2))
    exact ((entryObserved c.pc).append guardObserved).append initObserved
  simp only [List.length_append, observePolyCode_length]
  have head : (Crypto.Poly1305.RISCV64.callerEnter 352 ++ readInput ++ writeOrdinate).length ≤ 32 := by decide +kernel
  have tail : initConstants.length ≤ 32 := by decide +kernel
  simp only [List.length_append] at head
  omega


open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside)

theorem initConstants_frame (s : CPU) (valid : (⟨s.reg 2#5, 352⟩ : Region).Valid)
    (p : Addr) (outside : ¬(⟨s.reg 2#5, 352⟩ : Region).Contains p) :
    (execute initConstants s).mem.cells p = s.mem.cells p := by
  have sub (off : Nat) (fit : off + 8 ≤ 352) :
      8 ≤ (p - (s.reg 2#5 + BitVec.ofNat 64 off)).toNat :=
    caller_outside_delta (slice ⟨s.reg 2#5, 352⟩ off 8) (slice_valid valid fit (by decide)) p
      (fun hit => outside (slice_inside valid fit (by decide) p hit))
  have layouts : ∀ pair ∈ initWrites, pair.1 + 8 ≤ 352 := by
    simp only [initWrites, List.mem_cons, List.not_mem_nil, or_false]
    intro pair h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [initWrites_memory]
  generalize initWrites = writes at layouts ⊢
  generalize s.mem = m
  induction writes generalizing m with
  | nil => rfl
  | cons word rest ih =>
    change (storeWords (m.write64 (s.reg 2#5 + BitVec.ofNat 64 word.1) word.2) (s.reg 2#5) rest).cells p = _
    rw [ih (fun pair h => layouts pair (List.mem_cons_of_mem _ h)) _]
    exact write64_cells_outside _ _ _ _ (sub _ (layouts word List.mem_cons_self))

attribute [local irreducible] runRange preparedInput savedFrame initConstants

theorem initializedEntry_spill_frame {s : CPU} (valid : (frameArea s).Valid)
    (inputValid : (inputArea s).Valid) (frameInput : (frameArea s).Disjoint (inputArea s))
    (p : Addr) (outside : ¬(⟨(frameArea s).base, 352⟩ : Region).Contains p) :
    (initializedEntry s).mem.cells p = (savedFrame s).mem.cells p := by
  let prepared := preparedInput (savedFrame s)
  let checked := runRange prepared
  have effects := rangeFromEntry_effect s valid inputValid frameInput
  have validLocal : (⟨(frameArea s).base, 352⟩ : Region).Valid := by
    have localValid := slice_valid (off := 0) (count := 352) valid (by change 0 + 352 ≤ 464; decide) (by decide)
    simpa only [slice, BitVec.add_zero] using localValid
  have room : (⟨checked.reg 2#5, 352⟩ : Region).Valid := effects.2.2.2.symm ▸ validLocal
  have away : ¬(⟨checked.reg 2#5, 352⟩ : Region).Contains p := effects.2.2.2.symm ▸ outside
  have ordAway : ¬(ordinateArea s).Contains p := by
    intro h
    apply outside
    change (frameArea s).base.toNat ≤ p.toNat ∧ p.toNat < (frameArea s).base.toNat + 352
    change (frameArea s).base.toNat ≤ p.toNat ∧ p.toNat < (frameArea s).base.toNat + 32 at h
    omega
  have memory : checked.mem = prepared.mem := effects.2.2.1
  change (execute initConstants checked).mem.cells p = (savedFrame s).mem.cells p
  rw [initConstants_frame checked room p away, memory]
  change (preparedInput (savedFrame s)).mem.cells p = (savedFrame s).mem.cells p
  exact preparedInput_outside valid p ordAway

def CandidateTrace (base : Addr) (s : CPU) (events : List (List Crypto.RISCV64.Access)) : Prop :=
  ∃ setup fields, events = setup ++ fields ∧
    PublicTrace base s ([.control .entry] ++ originalGuard s ++ [.control .initialize]) setup ∧
    PrefixTrace base (initializedEntry s) 18 fields

theorem CandidateTrace.paired {base : Addr} {s t : CPU} {scopeA scopeB : BorrowScope} {a b : List (List Crypto.RISCV64.Access)}
    (left : CandidateTrace base s a) (right : CandidateTrace base t b)
    (leftEntry : RangeInvocation base scopeA s) (other : RangeInvocation base scopeB t)
    (sp : s.reg 2#5 = t.reg 2#5) (input : s.reg 10#5 = t.reg 10#5) (out : s.reg 11#5 = t.reg 11#5)
    (same : canonicalInteger s = canonicalInteger t) : a = b := by
  obtain ⟨leftSetup, leftFields, shape, prefixTrace, stageTrace⟩ := left
  obtain ⟨rightSetup, rightFields, otherShape, otherPrefix, otherStages⟩ := right
  have guards := originalGuard_paired leftEntry other same
  rw [← guards] at otherPrefix
  have stack (u : CPU) (ok : (frameArea u).Valid) (fit : (inputArea u).Valid)
      (separate : (frameArea u).Disjoint (inputArea u)) :
      (initializedEntry u).reg 2#5 = localStack u :=
    (initConstants_effect (runRange (preparedInput (savedFrame u)))).2.1.trans
      (rangeFromEntry_effect u ok fit separate).2.2.2
  have frame := (stack s leftEntry.frameFits leftEntry.inputFits leftEntry.frameInput).trans
    ((congrArg (· - 464#64) sp).trans (stack t other.frameFits other.inputFits other.frameInput).symm)
  rw [shape, otherShape, prefixTrace.paired otherPrefix sp input out, stageTrace.paired otherStages frame]

theorem originalCandidateSail {base : Addr} {root : BorrowScope} {s : CPU}
    (c : RangeInvocation base root s)
    (validEncoding : canonicalInteger s % 2^255 < PointEncode.prime)
    (data : let checked := runRange (preparedInput (savedFrame s))
      ∀ a ∈ dataEvents initConstants checked, a.permitted checked.mem = true ∧ RAMWindow a.span.1 a.span.2)
    (context : ∀ events, BorrowedSailTrace root.protected s events (initializedEntry s) →
      (initializedEntry s).reg 2#5 = (frameArea s).base → PrefixContext base root (initializedEntry s))
    (literals : ∀ offset, SourceSlot (.literal offset) →
      fieldAt (initializedEntry s) (base + BitVec.ofNat 64 offset) = literalValue fieldOperations offset) :
    ∃ out events, BorrowedSailTrace root.protected s events out ∧ events.length ≤ 18 * fieldStageBound + 96 ∧
      PrefixContext base root out ∧ out.pc = base + 292#64 ∧ out.reg 2#5 = (frameArea s).base ∧
      out.reg 8#5 = (initializedEntry s).reg 8#5 ∧
      out.reg 9#5 = (initializedEntry s).reg 9#5 ∧
      CandidateValues out (toLE 32 (canonicalInteger s % 2^255)) ∧
      (∀ p, ¬(⟨(frameArea s).base, 352⟩ : Region).Contains p →
        ¬(powerScratch (initializedEntry s)).Contains p →
        out.mem.cells p = (savedFrame s).mem.cells p) ∧
      CandidateTrace base s events := by
  obtain ⟨startEvents, started, startCount, site, frame, y, z, o, entryTrace⟩ := originalInitSail c validEncoding data
  let boot := initializedEntry s
  let fields : Fields Encoding := fun offset => fieldAt boot (localField boot offset).base
  have initial : PrefixState base boot fields 0 := ⟨site, fun offset _ => rfl, literals⟩
  obtain ⟨out, events, path⟩ := runPrefix (context startEvents started frame) initial 18 (by decide)
  have candidate := path.state.candidate z o
  change fieldAt boot (localField boot 0).base = _ at y
  rw [show fields 0 = toLE 32 (canonicalInteger s % 2^255) from y] at candidate
  refine ⟨out, startEvents ++ events, started.append path.sail, ?_, path.context, path.state.pc,
    path.sp.trans frame, path.output, path.sign, candidate, ?_, ⟨startEvents, events, rfl, entryTrace, path.observed⟩⟩
  · simp only [List.length_append]
    have h := path.count
    omega
  intro p outside nested
  have room : ¬(⟨boot.reg 2#5, 352⟩ : Region).Contains p := frame.symm ▸ outside
  exact (path.keeps p room nested).trans
    (initializedEntry_spill_frame c.frameFits c.inputFits c.frameInput p outside)


end Crypto.Ed25519.PointDecode.RISCV64
