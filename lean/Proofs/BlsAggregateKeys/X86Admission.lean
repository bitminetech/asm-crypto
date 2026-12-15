import Proofs.BlsKeyValidatePoint.X86Equal
import Proofs.BlsAggregateKeys.X86Linked
import Proofs.BlsAggregateKeys.X86Launch
import Proofs.BlsKeyValidate.X86Static

set_option maxRecDepth 24000
set_option maxHeartbeats 11000000

namespace Crypto.BlsAggregateKeys.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid slices_disjoint)
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsG1Uncompress.X86_64 (callerInput callerLink callerOutput callerEncoded CallerImage linkedCode linkedLiteral)
open Crypto.BlsKeyValidatePoint.X86_64 (parserBase subgroupBase fullStack CallSite SubgroupLiterals byteView_cells)
open Crypto.BlsG1Uncompress.ARM64 (words_of_same_cells)
open Crypto.BlsG1InSubgroup.X86_64 (read_word_of_frame)
open Crypto.BlsG1Mul.Standard.X86_64 (clippedAuthority)
open Crypto.Keccak256 (byteLength)

open Crypto.BlsKeyValidate.X86_64 (preserve_literals)

def addCode (adx : Bool) (base p : Val) : Prop :=
  if adx then ∃ i, (BlsG1AddAffine.X86_64.ADX.imageRegion base i).Contains p
  else ∃ i, (BlsG1AddAffine.X86_64.imageRegion base i).Contains p

def addPool (adx : Bool) (base p : Val) : Prop :=
  if adx then ∃ i, (BlsG1AddAffine.X86_64.ADX.poolRegion base i).Contains p
  else ∃ i, (BlsG1AddAffine.X86_64.poolRegion base i).Contains p

def workStack (s : Cpu) := (layoutAt s).area
def imageRegion (base : Val) : Region := ⟨base,byteLength instructions⟩

def codeAt (adx : Bool) (base p : Val) : Prop :=
  ((imageRegion base).Contains p ∨ addCode adx (addBase base) p) ∨
    BlsKeyValidatePoint.X86_64.codeAt adx (validateBase base) p

def otherData (adx : Bool) (base : Val) (s : Cpu) (p : Val) : Prop :=
  (callerLink s).Contains p ∨ (oneLiteral base).Contains p ∨ addPool adx (addBase base) p

def scopeAt (adx : Bool) (base : Val) (s : Cpu) : BorrowScope where
  shared p := codeAt adx base p ∨ BlsKeyValidatePoint.X86_64.literalAt adx (validateBase base) p ∨
    (header s).region.Contains p ∨ otherData adx base s p
  exclusive p := (workStack s).Contains p ∨ (output s).Contains p

def authority (adx : Bool) (base : Val) (s : Cpu) (actual : Authority) : Authority :=
  clippedAuthority actual (scopeAt adx base s) (codeAt adx base)

def childAuthority (adx : Bool) (base : Val) (s t : Cpu) (actual : Authority) : Authority :=
  BlsKeyValidatePoint.X86_64.callerAuthority adx (validateBase base) t (authority adx base s actual)

def readAt (adx : Bool) (base : Val) (s : Cpu) (p : Val) : Prop :=
  (workStack s).Contains p ∨ otherData adx base s p ∨ (header s).region.Contains p ∨
    BlsKeyValidatePoint.X86_64.literalAt adx (validateBase base) p

theorem readAt.protected {adx base s p} (h : readAt adx base s p) :
    (scopeAt adx base s).protected p := by
  rcases h with stack | link | input | literal
  · exact .inr (.inl stack)
  · exact .inl (.inr (.inr (.inr link)))
  · exact .inl (.inr (.inr (.inl input)))
  · exact .inl (.inr (.inl literal))

structure Resources (adx : Bool) (base : Val) (s : Cpu) (actual : Authority) : Prop where
  pc : s.rip = base
  live : s.ms = none
  room : 3000 ≤ (s.regs.get .rsp).toNat
  stackAlign : (s.regs.get .rsp).toNat % 16 = 8
  placed : Placed s
  one : literal (byteView s.mem) (oneLiteral base).base
  validateTarget : canonical (validateBase base) = true
  addTarget : canonical (addBase base) = true
  linkValid : (callerLink s).Valid
  returnPC : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  imageValid : (imageRegion base).Valid
  pointValid : (BlsKeyValidatePoint.X86_64.imageRegion adx (validateBase base) (.inl ())).Valid
  ownCode : loaded instructions base s
  pointCode : loaded (BlsKeyValidatePoint.X86_64.bytes adx) (validateBase base) s
  parser : CallerImage adx (parserBase (validateBase base)) s
  subgroup : BlsKeyValidatePoint.X86_64.SubgroupStatic adx (validateBase base) (authority adx base s actual) s
  literals : SubgroupLiterals adx (subgroupBase (validateBase base)) s
  separated : ∀ p, (scopeAt adx base s).exclusive p → ¬(scopeAt adx base s).shared p
  outputSeparate : (workStack s).Disjoint (output s)
  canonical : ∀ p, (scopeAt adx base s).protected p → X86.canonical p = true
  read : ∀ p, readAt adx base s p → actual.readable p
  write : ∀ p, (scopeAt adx base s).exclusive p → actual.writable p
  execute : ∀ p, codeAt adx base p → actual.executable p
  childParser : X86.canonical (parserBase (validateBase base)) = true
  childSubgroup : X86.canonical (subgroupBase (validateBase base)) = true
  childReject : X86.canonical (validateBase base + 414#64) = true
  childParserLink : X86.canonical (CallSite.parser.link (validateBase base)) = true

theorem Resources.code {adx base s actual} (r : Resources adx base s actual) :
    Crypto.Poly1305.X86_64.CodeAuthority instructions base (authority adx base s actual) := by
  constructor
  · intro i bound
    have h : codeAt adx base (base + BitVec.ofNat 64 i) :=
      .inl (.inl (caller_region_contains_offset _ r.imageValid i bound))
    exact ⟨r.canonical _ (.inl (.inl h)), r.execute _ h, h⟩
  · intro p x w
    exact r.separated p w.2 (.inl x.2)

theorem work_valid {s : Cpu} (r : 3000 ≤ (s.regs.get .rsp).toNat) : (workStack s).Valid :=
  (stack_good s r).valid

structure Entered (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = validateBase base
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp - 496#64
  scratch : t.regs.get .rsi = s.regs.get .rsp - 488#64 + 144#64
  input : ∃ i, i < (header s).count ∧ callerInput t = (header s).slot i
  link : t.mem.readSize .q (t.regs.get .rsp) = Child.validate.link base

theorem child_regions {base : Val} {s t : Cpu} (entry : Entered base s t) :
    fullStack t = slice (workStack s) 0 2512 ∧
    BlsKeyValidatePoint.X86_64.workStack t = slice (workStack s) 0 2504 ∧
    callerLink t = slice (workStack s) 2504 8 ∧
    callerOutput t = slice (workStack s) 2656 144 := by
  simp only [fullStack, BlsKeyValidatePoint.X86_64.workStack, workStack, layoutAt, Stack.area, Stack.bytes, Crypto.HMACSHA256.stackRegion, callerLink, callerOutput,
    slice, entry.stack, entry.scratch]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> bv_omega

theorem child_exclusive {adx base s t actual} (r : Resources adx base s actual)
    (entry : Entered base s t) (p : Val)
    (h : (BlsKeyValidatePoint.X86_64.scope adx (validateBase base) t).exclusive p) :
    (workStack s).Contains p := by
  obtain ⟨_, work, _, point⟩ := child_regions entry
  have valid := work_valid r.room
  rcases h with h | h
  · exact slice_inside _ _ _ valid (by decide : 0 + 2504 ≤ 3000) (by decide) p (work ▸ h)
  · exact slice_inside _ _ _ valid (by decide : 2656 + 144 ≤ 3000) (by decide) p (point ▸ h)

private theorem parser_image {adx base s t actual es} (r : Resources adx base s actual)
    (path : LinkedReplay (family adx base) (authority adx base s actual) s es t) :
    CallerImage adx (parserBase (validateBase base)) t := by
  let old := r.parser
  have frozen p (shared : (scopeAt adx base s).shared p) : t.mem.read p = s.mem.read p :=
    path.keeps_unwritable p (fun h => r.separated p h.2 shared)
  refine ⟨?_, old.codeValid, old.literalValid, old.literalAligned, ?_, ?_⟩
  · intro image j offset
    have held := caller_region_contains_offset _ (old.codeValid image) j offset
    have same := frozen _ (.inl (.inr ⟨.inr (.inl image), held⟩))
    change UInt8.ofBitVec (t.mem.read ((BlsG1Uncompress.X86_64.imageRegion adx (parserBase (validateBase base)) image).base + BitVec.ofNat 64 j)) = _
    rw [same]
    exact old.code image j offset
  · intro k
    have same p (hit : (linkedLiteral adx (parserBase (validateBase base)) k).Contains p) :=
      byteView_cells (frozen p (.inr (.inl (.inl ⟨k, hit⟩))))
    have fits : 48 ≤ (linkedLiteral adx (parserBase (validateBase base)) k).bytes := by
      cases adx <;> cases k <;> exact of_decide_eq_true rfl
    rw [words_of_same_cells _ (old.literalValid k) fits same]
    exact old.words k
  · intro k member
    have same p (hit : (linkedLiteral adx (parserBase (validateBase base)) k).Contains p) :=
      byteView_cells (frozen p (.inr (.inl (.inl ⟨k, hit⟩))))
    have fits : 48 + 8 ≤ (linkedLiteral adx (parserBase (validateBase base)) k).bytes := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;> cases adx <;> exact of_decide_eq_true rfl
    exact (read_word_of_frame (old.literalValid k) same 48 fits).trans (old.inverse k member)


theorem admit {adx base s t actual es} (r : Resources adx base s actual)
    (entry : Entered base s t)
    (path : LinkedReplay (family adx base) (authority adx base s actual) s es t) :
    BlsKeyValidatePoint.X86_64.Resources adx (validateBase base) (childAuthority adx base s t actual) t := by
  let child := validateBase base
  let childScope := BlsKeyValidatePoint.X86_64.scope adx child t
  let rights := childAuthority adx base s t actual
  let work := BlsKeyValidatePoint.X86_64.workStack t
  obtain ⟨whole, workArea, linkArea, pointArea⟩ := child_regions entry
  have valid := work_valid r.room
  obtain ⟨i,lt,slot⟩ := entry.input
  have input (p) (hit : (callerInput t).Contains p) : (header s).region.Contains p :=
    r.placed.input.slot_inside i lt p (slot ▸ hit)
  have childRoom : 2504 ≤ (t.regs.get .rsp).toNat := by
    rw [entry.stack, BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using Nat.le_trans (by decide : 496 ≤ 3000) r.room)]
    have := r.room
    change 2504 ≤ (s.regs.get .rsp).toNat - 496
    omega
  have childAlign : (t.regs.get .rsp).toNat % 16 = 8 := by
    rw [entry.stack, BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using Nat.le_trans (by decide : 496 ≤ 3000) r.room)]
    have ha := r.stackAlign
    have hs := r.room
    change ((s.regs.get .rsp).toNat - 496) % 16 = 8
    omega
  have read p (h : childScope.protected p) (owns : readAt adx base s p) :
      canonical p = true ∧ rights.readable p :=
    ⟨r.canonical p owns.protected, ⟨⟨r.read p owns, owns.protected⟩, h⟩⟩
  have write p (h : childScope.exclusive p) : canonical p = true ∧ rights.writable p :=
    let owns := child_exclusive r entry p h
    ⟨r.canonical p (.inr (.inl owns)), ⟨⟨r.write p (.inl owns), .inl owns⟩, h⟩⟩
  have exec p (h : BlsKeyValidatePoint.X86_64.codeAt adx child p) : canonical p = true ∧ rights.executable p :=
    ⟨r.canonical p (.inl (.inl (.inr h))), ⟨⟨r.execute p (.inr h), .inr h⟩, h⟩⟩
  have apart p (h : childScope.exclusive p) (shared : (scopeAt adx base s).shared p) : False :=
    r.separated p (.inl (child_exclusive r entry p h)) shared
  have frozen p (shared : (scopeAt adx base s).shared p) : t.mem.read p = s.mem.read p :=
    path.keeps_unwritable p (fun h => r.separated p h.2 shared)
  have frame (p : Val) (h : (fullStack t).Contains p) : childScope.protected p := by
    have baseRel : (fullStack t).base.toNat = (t.regs.get .rsp).toNat - 2504 := by
      change ((t.regs.get .rsp) - 2504#64).toNat = _
      rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using childRoom)]
      rfl
    change (fullStack t).base.toNat ≤ p.toNat ∧ p.toNat < (fullStack t).base.toNat + 2512 at h
    by_cases before : p.toNat < (t.regs.get .rsp).toNat
    · apply Or.inr; apply Or.inl
      change (fullStack t).base.toNat ≤ p.toNat ∧ p.toNat < (fullStack t).base.toNat + 2504
      omega
    · apply Or.inl; right; right; right
      change (t.regs.get .rsp).toNat ≤ p.toNat ∧ p.toNat < (t.regs.get .rsp).toNat + 8
      omega
  have pointExe p (h : (BlsKeyValidatePoint.X86_64.imageRegion adx child (.inl ())).Contains p) :
      BlsKeyValidatePoint.X86_64.codeAt adx child p := ⟨.inl (), h⟩
  have parsExe p (h : linkedCode adx (parserBase child) p) :
      BlsKeyValidatePoint.X86_64.codeAt adx child p := by
    obtain ⟨i, hit⟩ := h
    exact ⟨.inr (.inl i), hit⟩
  have groupExe p (h : BlsG1InSubgroup.X86_64.codeAt adx (subgroupBase child) p) :
      BlsKeyValidatePoint.X86_64.codeAt adx child p := by
    obtain ⟨i, hit⟩ := h
    exact ⟨.inr (.inr i), hit⟩
  have pointCode : CodeAuthority (BlsKeyValidatePoint.X86_64.bytes adx) child rights := by
    refine ⟨?_, fun p x w => apart p w.2 (.inl (.inr x.2))⟩
    intro j fits
    have h := caller_region_contains_offset _ r.pointValid j fits
    exact exec _ (pointExe _ h)
  have pointLoaded : loaded (BlsKeyValidatePoint.X86_64.bytes adx) child t := by
    intro j fits
    have h := caller_region_contains_offset _ r.pointValid j fits
    change UInt8.ofBitVec (t.mem.read (child + BitVec.ofNat 64 j)) = _
    have loc : BlsKeyValidatePoint.X86_64.codeAt adx child (child + BitVec.ofNat 64 j) := pointExe _ h
    rw [frozen _ (.inl (.inr loc))]
    exact r.pointCode j fits
  have outApart : (fullStack t).Disjoint (callerOutput t) := by
    rw [whole, pointArea]
    exact slices_disjoint _ _ _ _ _ valid (by decide : 0 + 2512 ≤ 2656)
      (by decide : 2656 + 144 ≤ 3000) (by decide) (by decide)
  have linkApart p (h : childScope.exclusive p) (link : (callerLink t).Contains p) : False := by
    rw [linkArea] at link
    rcases h with h | h
    · rw [workArea] at h
      exact slices_disjoint _ _ _ _ _ valid (by decide : 0 + 2504 ≤ 2504)
        (by decide : 2504 + 8 ≤ 3000) (by decide) (by decide) p ⟨h, link⟩
    · rw [pointArea] at h
      exact slices_disjoint _ _ _ _ _ valid (by decide : 2504 + 8 ≤ 2656)
        (by decide : 2656 + 144 ≤ 3000) (by decide) (by decide) p ⟨link, h⟩
  have returnGood : canonical (t.mem.readSize .q (t.regs.get .rsp)) = true := by
    rw [entry.link]
    have h := caller_region_contains_offset (imageRegion base) r.imageValid 223
      (by decide +kernel : 223 < byteLength instructions)
    exact r.canonical _ (.inl (.inl (.inl (.inl h))))
  refine ⟨⟨entry.pc, entry.live, pointCode, pointLoaded, childRoom, ?_, fun p h => read p (frame p h)
        (.inl (slice_inside _ _ _ valid (by decide : 0 + 2512 ≤ 3000) (by decide) p (whole ▸ h))),
      fun p h => write p (.inl h), r.childParser, r.childSubgroup, r.childReject⟩,
    ⟨?_, fun p h => write p (.inr h), outApart, returnGood⟩,
    ⟨parser_image r path, childAlign, r.childParserLink, slot.symm ▸ r.placed.input.slot_valid i lt,
      fun p h => read p (.inl (.inr (.inr (.inl h)))) (.inr (.inr (.inl (input p h)))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, r.subgroup.valid, fun p h => exec p (groupExe p h), ?_, ?_, r.subgroup.link⟩,
    preserve_literals r.literals (fun p h => frozen p (.inr (.inl (.inr h)))), ?_, ?_⟩
  · rw [whole]; exact slice_valid _ _ _ valid (by decide : 0 + 2512 ≤ 3000) (by decide)
  · rw [pointArea]; exact slice_valid _ _ _ valid (by decide : 2656 + 144 ≤ 3000) (by decide)
  · intro p h
    exact apart p (.inl h.1) (.inr (.inr (.inl (input p h.2))))
  · intro p h
    exact r.canonical p (.inl (.inl (.inr (parsExe p h))))
  · intro p h
    exact (exec p (parsExe p h)).2
  · intro p h w
    exact apart p w.2 (.inl (.inr (parsExe p h)))
  · intro p h code
    exact apart p (.inl h) (.inl (.inr (parsExe p code)))
  · intro k p h
    exact read p (.inl (.inr (.inl (.inl ⟨k, h⟩)))) (.inr (.inr (.inr (.inl ⟨k, h⟩))))
  · intro k p h
    exact apart p (.inl h.1) (.inr (.inl (.inl ⟨k, h.2⟩)))
  · intro k p h w
    exact apart p w.2 (.inr (.inl (.inl ⟨k, h⟩)))
  · intro i j fits
    have h := caller_region_contains_offset _ (r.subgroup.valid i) j fits
    change UInt8.ofBitVec (t.mem.read ((BlsG1InSubgroup.X86_64.imageRegion adx (subgroupBase child) i).base +
      BitVec.ofNat 64 j)) = _
    rw [frozen _ (.inl (.inr (groupExe _ ⟨i, h⟩)))]
    exact r.subgroup.image i j fits
  · intro p h
    exact read p (.inl (.inr (.inl (.inr h)))) (.inr (.inr (.inr (.inr h))))
  · intro p h w
    exact apart p w.2 (h.elim (fun code => .inl (.inr (groupExe p code))) (fun lit => .inr (.inl (.inr lit))))
  · intro p h w
    exact apart p w.2 (.inr (.inr (.inl (input p h))))
  · intro p h w
    exact linkApart p w.2 h

end Crypto.BlsAggregateKeys.X86_64
