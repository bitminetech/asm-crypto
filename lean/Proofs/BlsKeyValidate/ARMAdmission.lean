import Proofs.BlsKeyValidate.ARMTrace
import Proofs.BlsKeyValidatePointEqual
import Reference.BlsKeyValidate

set_option maxRecDepth 21000
set_option maxHeartbeats 10000000

namespace Crypto.BlsKeyValidate.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (call_state)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside)
open Crypto.BlsG1Uncompress.ARM64 (input inputBytes words_of_same_cells word_of_same_cells)
open Crypto.BlsKeyValidatePoint.ARM64 (ParserResources SubgroupStatic ImmutablePool SerialResources
  parserBase subgroupBase parserInput outputPoint DoublePool AddPool OnePool ProductPool SumPool
  codeFootprint)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)

def stack (s : State) : Region := ⟨s.sp - 2880#64, 2880⟩
def output (s : State) : Region := ⟨s.readReg64 .x1, 8⟩
def saved (s : State) : Region := regionSlice (stack s) 2784 96
def staged (s : State) : Region := regionSlice (stack s) 2640 144

def scopeAt (base : Address) (s : State) : BorrowScope where
  shared p := (⟨base, 92⟩ : Region).Contains p ∨
    (BlsKeyValidatePoint.ARM64.scopeAt (pointBase base) s).shared p
  exclusive p := (stack s).Contains p ∨ (output s).Contains p

structure Resources (base : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  outerImage : (imageAt base (.inl ())).CodeLoaded s.mem
  pointImage : (BlsKeyValidatePoint.ARM64.imageAt (pointBase base) .wrapper).CodeLoaded s.mem
  entryAligned : base.toNat % 4 = 0
  linkAligned : (s.readReg64 .lr).toNat % 4 = 0
  stackSpace : 2880 ≤ s.sp.toNat
  stackSeparate : ∀ p, (stack s).Contains p → ¬ (scopeAt base s).shared p
  stackRead : ∀ p, (stack s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (stack s).Contains p → s.mem.canWrite p 1 = true
  outputValid : (output s).Valid
  outputAligned : (output s).base.toNat % 8 = 0
  outputSeparate : ∀ p, (output s).Contains p → ¬ ((scopeAt base s).shared p ∨ (stack s).Contains p)
  outputWrite : ∀ p, (output s).Contains p → s.mem.canWrite p 1 = true
  parser : ParserResources (pointBase base) s
  subgroup : SubgroupStatic (pointBase base) s

theorem stack_valid {s : State} (space : 2880 ≤ s.sp.toNat) : (stack s).Valid := by
  unfold stack Region.Valid
  rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using space)]
  change s.sp.toNat - 2880 + 2880 ≤ 2^64
  have bound := s.sp.isLt
  omega

theorem saved_address (s : State) : (saved s).base = s.sp - 96#64 := by
  unfold saved stack regionSlice
  bv_omega

theorem entered_stack {s t : State} (placed : t.sp = s.sp - 240#64) :
    BlsKeyValidatePoint.ARM64.stack t = regionSlice (stack s) 0 2640 := by
  unfold BlsKeyValidatePoint.ARM64.stack stack regionSlice
  rw [placed]
  congr 1
  bv_omega

theorem entered_output {s t : State} (placed : t.sp = s.sp - 240#64)
    (dst : t.readReg64 .x1 = t.sp) : outputPoint t = staged s := by
  unfold outputPoint staged stack regionSlice
  rw [dst, placed]
  congr 1
  bv_omega

def launched (s : State) : State := execute pointCall (runDecoded capture s)

def launchTrace (base sp : Address) : List InstructionObservation :=
  captureEvents base sp ++ [⟨base + 40#64, pointBase base, sp - 240#64, sp - 240#64, []⟩]

structure Launched (base : Address) (s t : State) : Prop where
  run : LinkedExecution (imageAt base) s (launchTrace base s.sp) t
  pc : t.pc = pointBase base
  link : t.readReg64 .lr = base + 44#64
  stack : t.sp = s.sp - 240#64
  input : t.readReg64 .x0 = s.readReg64 .x0
  point : t.readReg64 .x1 = t.sp
  destination : t.readReg64 .x20 = s.readReg64 .x1
  memory : t.mem = frameMem s 96#64
  live : t.status = .Running
  frame : ∀ p, ¬ (saved s).Contains p → t.mem.cells p = s.mem.cells p

theorem launch {base : Address} {s : State} (r : Resources base s) :
    Launched base s (launched s) := by
  have valid := stack_valid r.stackSpace
  have saveValid : (saved s).Valid :=
    regionSlice_valid _ _ _ valid (by decide : 2784 + 96 ≤ 2880)
  have alignment := BlsG1Double.ARM64.aligned_sub _ 96#64 (beq_iff_eq.mp r.parser.alignedStack) (by decide)
  have writable (i : Fin 12) :
      s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    have grant := caller_region_write s.mem (saved s) saveValid
      (fun p h => r.stackWrite p (regionSlice_inside _ _ _ valid (by decide : 2784 + 96 ≤ 2880) p h))
      (8 * i.val) 8 (by have bounded := i.isLt; change 8 * i.val + 8 ≤ 96; omega)
    rwa [saved_address] at grant
  let captured := runDecoded capture s
  have cap := capture_effect s r.parser.alignedStack alignment writable
  have capturedPath := capture_path r.pc r.outerImage r.live r.parser.alignedStack alignment writable
  have atCall : captured.pc = base + 40#64 := cap.pc.trans (congrArg (· + 40#64) r.pc)
  obtain ⟨call, entry, link⟩ := point_call_step atCall (cap.live.trans r.live) (capturedPath.keeps_code r.outerImage)
  have regs : (launched s).sp = captured.sp ∧ (launched s).readReg64 .x20 = captured.readReg64 .x20 ∧
      (launched s).readReg64 .x0 = captured.readReg64 .x0 ∧
      (launched s).readReg64 .x1 = captured.readReg64 .x1 ∧
      (launched s).mem = captured.mem ∧ (launched s).status = captured.status := by
    unfold launched pointCall
    change _ ∧ (execute _ captured).readReg64 _ = _ ∧ _
    rw [call_state]
    simp (config := {decide := true}) [State.writeReg64, State.readReg64, Arm64.RegFile.read,
      Arm64.RegFile.write, State.setPC, captured]
  obtain ⟨sp, dst, src, point, mem, live⟩ := regs
  have path : LinkedExecution (imageAt base) s (launchTrace base s.sp) (launched s) := by
    unfold launchTrace
    rw [show s.sp - 240#64 = captured.sp from cap.stack.symm]
    exact capturedPath.append call
  have fullMem := mem.trans cap.memory
  refine ⟨path, entry, link, sp.trans cap.stack, src.trans cap.source,
    point.trans (cap.localPoint.trans sp.symm), dst.trans cap.output, fullMem,
    live.trans (cap.live.trans r.live), ?_⟩
  intro p away
  have unrelated := caller_outside_delta _ saveValid p away
  rw [saved_address] at unrelated
  rw [fullMem]
  exact writeWords_outside _ _ _ 12 p unrelated


theorem stage_input {base : Address} {s t : State} (r : Resources base s) (entry : Launched base s t) :
    inputBytes t = inputBytes s := by
  have same : input t = input s := by simp [input, entry.input]
  have cells (p : Address) (hit : (input s).Contains p) : t.mem.cells p = s.mem.cells p := by
    apply entry.frame
    intro hs
    exact r.stackSeparate p
      (regionSlice_inside _ _ _ (stack_valid r.stackSpace) (by decide : 2784 + 96 ≤ 2880) p hs)
      (.inr (.inl hit))
  unfold inputBytes
  rw [same, words_of_same_cells _ r.parser.inputValid (by decide : 48 ≤ 48) cells]

theorem admit {base : Address} {s t : State} (r : Resources base s) (entry : Launched base s t) :
    SerialResources (pointBase base) t := by
  let child := pointBase base
  have valid := stack_valid r.stackSpace
  have childStack := entered_stack entry.stack
  have childPoint := entered_output entry.stack entry.point
  have inside (p : Address) (h : (BlsKeyValidatePoint.ARM64.stack t).Contains p) : (stack s).Contains p :=
    regionSlice_inside _ _ _ valid (by decide : 0 + 2640 ≤ 2880) p (childStack ▸ h)
  have separate (p : Address) (h : (BlsKeyValidatePoint.ARM64.stack t).Contains p) :
      ¬ (scopeAt base s).shared p := r.stackSeparate p (inside p h)
  have stable (p : Address) (h : (scopeAt base s).shared p) : t.mem.cells p = s.mem.cells p :=
    entry.frame p (fun hs => r.stackSeparate p
      (regionSlice_inside _ _ _ valid (by decide : 2784 + 96 ≤ 2880) p hs) h)
  have inputSame : parserInput t = parserInput s := by simp [parserInput, input, entry.input]
  have reads {p : Address} (h : s.mem.canRead p 1 = true) := keeps_read entry.run _ _ h
  have writes {p : Address} (h : s.mem.canWrite p 1 = true) := keeps_write entry.run _ _ h
  have aligned : t.spAligned = true := by
    change ((t.sp &&& 15#64) == 0#64) = true
    rw [entry.stack, BlsG1Double.ARM64.aligned_sub _ _ (beq_iff_eq.mp r.parser.alignedStack) (by decide)]
    rfl
  have room : 2640 ≤ t.sp.toNat := by
    rw [entry.stack, BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using Nat.le_trans (by decide : 240 ≤ 2880) r.stackSpace)]
    have h := r.stackSpace
    change 2640 ≤ s.sp.toNat - 240
    omega
  have resumeAligned : (child + 48#64).toNat % 4 = 0 := by
    have eq : (child + 48#64).toNat % 4 = (base.toNat + ((-288 : Int).toNat) + 48) % 4 := by
      unfold child pointBase
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64)]
      rw [Nat.add_mod, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64)]
      simp [BlsKeyValidate.Image.arm64PointDelta, Nat.add_mod]
    rw [eq]
    have h := r.entryAligned
    omega
  have sameLiteral (k : BlsG1Uncompress.ARM64.Literal) (p : Address)
      (h : (BlsG1Uncompress.ARM64.literalArea (parserBase child) k).Contains p) :
      t.mem.cells p = s.mem.cells p := stable p (.inr (.inr (.inr (.inr (.inl ⟨k, h⟩)))))
  have parser : ParserResources child t := by
    refine ⟨room, aligned, r.parser.alignedEntry, resumeAligned, ?_, ?_,
      r.parser.codeValid, r.parser.literalValid, r.parser.literalAligned,
      fun i => entry.run.keeps_code (r.parser.loaded i), ?_, ?_, ?_, ?_,
      fun p h => reads (r.stackRead p (inside p h)),
      fun p h => writes (r.stackWrite p (inside p h)),
      fun k p h => reads (r.parser.literalRead k p h), ?_⟩
    · rw [inputSame]; exact r.parser.alignedInput
    · rw [inputSame]; exact r.parser.inputValid
    · intro p h
      exact separate p h.1 (.inr (.inl (by simpa only [inputSame] using h.2)))
    · intro i p h
      exact separate p h.1 (.inr (.inr (.inr (.inl ⟨i, h.2⟩))))
    · intro k p h
      exact separate p h.1 (.inr (.inr (.inr (.inr (.inl ⟨k, h.2⟩)))))
    · intro p h
      exact reads (r.parser.inputRead p (inputSame ▸ h))
    · constructor
      · intro k
        have fits : 48 ≤ (BlsG1Uncompress.ARM64.literalArea (parserBase child) k).bytes := by
          cases k <;> exact of_decide_eq_true rfl
        exact (words_of_same_cells _ (r.parser.literalValid k) fits (sameLiteral k)).trans (r.parser.literals.words k)
      · intro k member
        have fits : 48 + 8 ≤ (BlsG1Uncompress.ARM64.literalArea (parserBase child) k).bytes := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl <;> exact of_decide_eq_true rfl
        exact (word_of_same_cells _ (r.parser.literalValid k) 48 fits (sameLiteral k)).trans
          (r.parser.literals.inverse k member)
  let sub := r.subgroup
  have away {area : Region} (h : ∀ p, area.Contains p → (scopeAt base s).shared p) :
      (BlsKeyValidatePoint.ARM64.stack t).Disjoint area := fun p both => separate p both.1 (h p both.2)
  have pool {area : Region} (old : ImmutablePool s area)
      (h : ∀ p, area.Contains p → (scopeAt base s).shared p) : ImmutablePool t area :=
    ⟨old.valid, away h, fun p hit => reads (old.read p hit)⟩
  have words {area : Region} (old : ImmutablePool s area)
      (h : ∀ p, area.Contains p → (scopeAt base s).shared p) (fits : 48 ≤ area.bytes) :=
    words_of_same_cells area old.valid fits (fun p seen => stable p (h p seen))
  have word {area : Region} (old : ImmutablePool s area)
      (h : ∀ p, area.Contains p → (scopeAt base s).shared p) (off : Nat) (fits : off + 8 ≤ area.bytes) :=
    word_of_same_cells area old.valid off fits (fun p seen => stable p (h p seen))
  have doubles op p (h : (DoublePool child op).Contains p) : (scopeAt base s).shared p := by
    right; right; right; right; right; right; right; left
    exact ⟨op, h⟩
  have adds op p (h : (AddPool child op).Contains p) : (scopeAt base s).shared p := by
    right; right; right; right; right; right; right; right; left
    exact ⟨op, h⟩
  have one p (h : (OnePool child).Contains p) : (scopeAt base s).shared p := by
    right; right; right; right; right; right; right; right; right; left
    exact h
  have product p (h : (ProductPool child).Contains p) : (scopeAt base s).shared p := by
    right; right; right; right; right; right; right; right; right; right; left
    exact h
  have sum p (h : (SumPool child).Contains p) : (scopeAt base s).shared p := by
    right; right; right; right; right; right; right; right; right; right; right; left
    exact h
  have beta p (h : (BlsG1InSubgroup.ARM64.betaLiteral (subgroupBase child)).Contains p) :
      (scopeAt base s).shared p := by
    right; right; right; right; right; right; right; right; right; right; right; right; left
    exact h
  have scalar p (h : (BlsG1InSubgroup.ARM64.scalarLiteral (subgroupBase child)).Contains p) :
      (scopeAt base s).shared p := by
    right; right; right; right; right; right; right; right; right; right; right; right; right
    exact h
  have subgroup : SubgroupStatic child t := by
    refine ⟨sub.aligned, fun i => entry.run.keeps_code (sub.code i), sub.codeValid, ?_,
      sub.footprintValid, ?_, fun op => pool (sub.doubles op) (doubles op),
      fun op => pool (sub.adds op) (adds op), pool sub.one one, pool sub.product product,
      pool sub.sum sum, pool sub.beta beta, pool sub.scalar scalar, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, sub.sumAligned, ?_, sub.betaAligned, ?_⟩
    · intro i; apply away; intro p h
      right; right; right; right; right; left
      exact ⟨i, h⟩
    · intro i; apply away; intro p h
      right; right; right; right; right; right; left
      exact ⟨i, h⟩
    · intro op
      rw [words (sub.doubles op) (doubles op) (by cases op <;> exact of_decide_eq_true rfl)]
      exact sub.doublesValue op
    · intro op
      rw [words (sub.adds op) (adds op) (by cases op <;> exact of_decide_eq_true rfl)]
      exact sub.addsValue op
    · exact (word (sub.doubles .mul) (doubles .mul) 48 (of_decide_eq_true rfl)).trans sub.doubleInverse
    · exact (word (sub.adds .mul) (adds .mul) 48 (of_decide_eq_true rfl)).trans sub.addInverse
    · rw [words sub.one one (of_decide_eq_true rfl)]; exact sub.oneValue
    · exact (words sub.product product (of_decide_eq_true rfl)).trans sub.productValue
    · exact (word sub.product product 48 (of_decide_eq_true rfl)).trans sub.productInverse
    · exact (words sub.sum sum (of_decide_eq_true rfl)).trans sub.sumValue
    · rw [BlsFp2Mul.fieldValue, words sub.beta beta (of_decide_eq_true rfl)]; exact sub.betaValue
    · let addr := (BlsG1InSubgroup.ARM64.scalarLiteral (subgroupBase child)).base
      have cell (i : Nat) (fits : i + 8 ≤ 32) := word sub.scalar scalar i fits
      have w0 : t.mem.read64 addr = s.mem.read64 addr := by
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using cell 0 (by decide)
      have w8 : t.mem.read64 (addr + 8#64) = s.mem.read64 (addr + 8#64) := cell 8 (by decide)
      have w16 : t.mem.read64 (addr + 16#64) = s.mem.read64 (addr + 16#64) := cell 16 (by decide)
      have w24 : t.mem.read64 (addr + 24#64) = s.mem.read64 (addr + 24#64) := cell 24 (by decide)
      change (Crypto.P256.ModAdd.ARM64.readLimbs t.mem addr).value = _
      rw [show Crypto.P256.ModAdd.ARM64.readLimbs t.mem addr =
          Crypto.P256.ModAdd.ARM64.readLimbs s.mem addr by
        simp only [Crypto.P256.ModAdd.ARM64.readLimbs, w0, w8, w16, w24]]
      exact sub.scalarValue
  refine ⟨entry.pc, entry.live, entry.run.keeps_code r.pointImage, parser, subgroup, ?_, ?_, ?_⟩
  · rw [childPoint]
    exact regionSlice_valid _ _ _ valid (by decide : 2640 + 144 ≤ 2880)
  · rw [childPoint, childStack]
    intro p h
    exact regionSlices_disjoint _ _ _ _ _ valid (by decide : 0 + 2640 ≤ 2640)
      (by decide : 2640 + 144 ≤ 2880) p ⟨h.2, h.1⟩
  · intro p h
    exact writes (r.stackWrite p (regionSlice_inside _ _ _ valid (by decide : 2640 + 144 ≤ 2880)
      p (show (staged s).Contains p from childPoint ▸ h)))

end Crypto.BlsKeyValidate.ARM64
