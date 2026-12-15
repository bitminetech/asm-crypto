import Proofs.BlsAggregateKeys.ARMSaved
import Proofs.BlsAggregateKeys.ARMInitPath
import Proofs.BlsKeyValidatePointEqual

set_option maxRecDepth 22000
set_option maxHeartbeats 9000000

namespace Crypto.BlsAggregateKeys.ARM64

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

/-- Static resources for validation at a single list slot. The register view
    changes only the address at which the input extent is checked. -/
def keyView (s : State) (i : Nat) := s.writeReg64 .x0 ((header s).slot i).base

theorem keyView_source (s : State) (i : Nat) :
    (keyView s i).readReg64 .x0 = ((header s).slot i).base := by
  simp [keyView,State.readReg64,State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write]

def validateShared (base : Address) (s : State) (p : Address) :=
  (⟨base,336⟩ : Region).Contains p ∨
    (BlsKeyValidatePoint.ARM64.scopeAt (validateBase base) s).shared p

structure ValidationImage (base : Address) (s : State) : Prop where
  pointImage : (BlsKeyValidatePoint.ARM64.imageAt (validateBase base) .wrapper).CodeLoaded s.mem
  parser : ParserResources (validateBase base) s
  subgroup : SubgroupStatic (validateBase base) s
  stackSeparate : ∀ p, (layoutAt s).area.Contains p → ¬validateShared base s p
  stackRead : ∀ p, (layoutAt s).area.Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (layoutAt s).area.Contains p → s.mem.canWrite p 1 = true

structure ValidationEntry (base : Address) (s t : State) (i : Nat) : Prop where
  pc : t.pc = validateBase base
  live : t.status = .Running
  stack : t.sp = s.sp - 528#64
  input : t.readReg64 .x0 = ((header s).slot i).base
  point : t.readReg64 .x1 = t.sp + 144#64
  prefixPath : ∃ e, LinkedExecution (imageAt base) s e t
  memory : Preserves (layoutAt s) (frameMem s 96#64) t.mem

variable {base : Address} {s t : State} {i : Nat}

theorem ValidationEntry.stack_eq (e : ValidationEntry base s t i) :
    BlsKeyValidatePoint.ARM64.stack t = (layoutAt s).callee := by
  rw [Stack.callee_eq,BlsKeyValidatePoint.ARM64.stack,e.stack];rfl

theorem ValidationEntry.point_eq (e : ValidationEntry base s t i) :
    outputPoint t = (layoutAt s).point := by
  rw [Stack.point_eq,outputPoint,e.point,e.stack];rfl

theorem admit_validate (v : Placed s) (r : ValidationImage base (keyView s i))
    (entry : ValidationEntry base s t i) : SerialResources (validateBase base) t := by
  let child := validateBase base
  let origin := keyView s i
  obtain ⟨events,run⟩ := entry.prefixPath
  have space : 3168 ≤ s.sp.toNat := v.good.room
  have inside (p : Address) (h : (BlsKeyValidatePoint.ARM64.stack t).Contains p) :
      (layoutAt s).area.Contains p := by
    rw [entry.stack_eq] at h
    exact v.good.inside 0 2640 (by change 0 + 2640 ≤ 3168;decide) p h
  have separate (p : Address) (h : (BlsKeyValidatePoint.ARM64.stack t).Contains p) :
      ¬validateShared base origin p := r.stackSeparate p (inside p h)
  have stable (p : Address) (h : validateShared base origin p) : t.mem.cells p = origin.mem.cells p := by
    have away : ¬(layoutAt s).area.Contains p := fun hit => r.stackSeparate p hit h
    exact (entry.memory.outside v.good p away).trans ((saved_frame s v.good).outside v.good p away)
  have inputSame : parserInput t = parserInput origin := by
    simp only [parserInput,input,entry.input,origin,keyView_source]
  have reads {p : Address} (h : s.mem.canRead p 1 = true) := keeps_read run _ _ h
  have writes {p : Address} (h : s.mem.canWrite p 1 = true) := keeps_write run _ _ h
  have aligned : t.spAligned = true := by
    have sp : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp r.parser.alignedStack
    change ((t.sp &&& 15#64) == 0#64) = true
    rw [entry.stack,BlsG1Double.ARM64.aligned_sub _ _ sp (by decide)];rfl
  have room : 2640 ≤ t.sp.toNat := by
    rw [entry.stack,BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using Nat.le_trans (by decide : 528 ≤ 3168) space)]
    change 2640 ≤ s.sp.toNat - 528
    omega
  have resumeAligned : (child + 48#64).toNat % 4 = 0 := r.parser.alignedLink
  have sameLiteral (k : BlsG1Uncompress.ARM64.Literal) (p : Address)
      (h : (BlsG1Uncompress.ARM64.literalArea (parserBase child) k).Contains p) :
      t.mem.cells p = origin.mem.cells p := stable p (.inr (.inr (.inr (.inr (.inl ⟨k, h⟩)))))
  have parser : ParserResources child t := by
    refine ⟨room, aligned, r.parser.alignedEntry, resumeAligned, ?_, ?_,
      r.parser.codeValid, r.parser.literalValid, r.parser.literalAligned,
      fun i => run.keeps_code (r.parser.loaded i), ?_, ?_, ?_, ?_,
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
  have away {area : Region} (h : ∀ p, area.Contains p → validateShared base origin p) :
      (BlsKeyValidatePoint.ARM64.stack t).Disjoint area := fun p both => separate p both.1 (h p both.2)
  have pool {area : Region} (old : ImmutablePool origin area)
      (h : ∀ p, area.Contains p → validateShared base origin p) : ImmutablePool t area :=
    ⟨old.valid, away h, fun p hit => reads (old.read p hit)⟩
  have words {area : Region} (old : ImmutablePool origin area)
      (h : ∀ p, area.Contains p → validateShared base origin p) (fits : 48 ≤ area.bytes) :=
    words_of_same_cells area old.valid fits (fun p seen => stable p (h p seen))
  have word {area : Region} (old : ImmutablePool origin area)
      (h : ∀ p, area.Contains p → validateShared base origin p) (off : Nat) (fits : off + 8 ≤ area.bytes) :=
    word_of_same_cells area old.valid off fits (fun p seen => stable p (h p seen))
  have doubles op p (h : (DoublePool child op).Contains p) : validateShared base origin p := by
    right; right; right; right; right; right; right; left
    exact ⟨op, h⟩
  have adds op p (h : (AddPool child op).Contains p) : validateShared base origin p := by
    right; right; right; right; right; right; right; right; left
    exact ⟨op, h⟩
  have one p (h : (OnePool child).Contains p) : validateShared base origin p := by
    right; right; right; right; right; right; right; right; right; left
    exact h
  have product p (h : (ProductPool child).Contains p) : validateShared base origin p := by
    right; right; right; right; right; right; right; right; right; right; left
    exact h
  have sum p (h : (SumPool child).Contains p) : validateShared base origin p := by
    right; right; right; right; right; right; right; right; right; right; right; left
    exact h
  have beta p (h : (BlsG1InSubgroup.ARM64.betaLiteral (subgroupBase child)).Contains p) :
      validateShared base origin p := by
    right; right; right; right; right; right; right; right; right; right; right; right; left
    exact h
  have scalar p (h : (BlsG1InSubgroup.ARM64.scalarLiteral (subgroupBase child)).Contains p) :
      validateShared base origin p := by
    right; right; right; right; right; right; right; right; right; right; right; right; right
    exact h
  have subgroup : SubgroupStatic child t := by
    refine ⟨sub.aligned, fun i => run.keeps_code (sub.code i), sub.codeValid, ?_,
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
  refine ⟨entry.pc,entry.live,run.keeps_code r.pointImage,parser,subgroup,?_,?_,?_⟩
  · rw [entry.point_eq]
    exact v.good.extent _ _ (by change 2640 + 144 + 144 ≤ 3168;decide)
  · rw [entry.point_eq,entry.stack_eq]
    exact fun p hit => v.good.callee_workspace p ⟨hit.2,v.good.point_inside _ hit.1⟩
  · rw [entry.point_eq]
    exact fun p hit => writes (r.stackWrite p
      (v.good.inside _ _ v.good.workspace_fits p (v.good.point_inside _ hit)))

end Crypto.BlsAggregateKeys.ARM64
