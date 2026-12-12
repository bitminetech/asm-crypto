import Proofs.Ed25519PointDecode.ARM64FieldChildren
import Proofs.Ed25519PointDecode.ARM64RangeFromEntry

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64 Crypto.Baseline
open Crypto.X25519.Add (fieldRegion)
open Crypto.Ed25519.PointEncode.ARM64 (alignedOffset slice slice_inside slice_valid disjointSlices)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def FieldStage.argument (stage : FieldStage) (r : Reg) : Argument :=
  ((stage.args.find? fun a => decide (a.1 = r)).map Prod.snd).getD (.register r)

def FieldStage.destination (stage : FieldStage) : Argument :=
  stage.argument (if stage.operation = .freeze then .x1 else .x2)

set_option maxRecDepth 16000 in
private theorem stageHasArguments :
    ∀ i : Fin fieldStages.size, let stage := stageAt i
      (stage.args.any fun a => decide (a.1 = .x0)) = true ∧
      (stage.args.any fun a => decide (a.1 = .x1)) = true ∧
      (stage.operation ≠ .freeze → (stage.args.any fun a => decide (a.1 = .x2)) = true) := by decide +kernel

theorem stageArgument_effect (i : Fin fieldStages.size) (base : BitVec 64) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (r : Reg) (found : ((stageAt i).args.any fun a => decide (a.1 = r)) = true) :
    (enterField i s).readReg64 r = ((stageAt i).argument r).address base s := by
  have same := (fieldStage_arguments_effect i base s pc).arguments
  change (stageAt i).args.map (fun pair => (enterField i s).readReg64 pair.1) =
    (stageAt i).args.map (fun pair => pair.2.address base s) at same
  unfold FieldStage.argument
  generalize (stageAt i).args = args at same found ⊢
  induction args with
  | nil => simp at found
  | cons a rest ih =>
    obtain ⟨reg, arg⟩ := a
    simp only [List.map_cons, List.cons.injEq] at same
    by_cases yes : reg = r
    · subst reg
      simpa using same.1
    · have no : decide (reg = r) = false := decide_eq_false yes
      simp only [List.any_cons, no, Bool.false_or] at found
      simpa only [List.find?_cons, no, Bool.false_eq_true] using ih same.2 found

theorem stageArgument_bindings (i : Fin fieldStages.size) (base : BitVec 64) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC) :
    let stage := stageAt i
    let u := enterField i s
    u.readReg64 .x0 = (stage.argument .x0).address base s ∧
    u.readReg64 .x1 = (stage.argument .x1).address base s ∧
    (stage.operation ≠ .freeze → u.readReg64 .x2 = (stage.argument .x2).address base s) := by
  exact ⟨stageArgument_effect i base s pc _ (stageHasArguments i).1,
    stageArgument_effect i base s pc _ (stageHasArguments i).2.1,
    fun h => stageArgument_effect i base s pc _ ((stageHasArguments i).2.2 h)⟩

def localSlots (s : State) : Region := ⟨s.sp, 352⟩
def localField (s : State) (off : Nat) : Region := fieldRegion (s.sp + BitVec.ofNat 64 off)
def outField (s : State) : Region := fieldRegion (s.readReg64 .x19 + 96#64)
def literalField (base : BitVec 64) (off : Nat) : Region := fieldRegion (base + BitVec.ofNat 64 off)

def LocalSlot : Argument → Prop
  | .pointer .sp off => off % 32 = 0 ∧ off + 32 ≤ 352
  | _ => False

instance (a : Argument) : Decidable (LocalSlot a) := by
  cases a with
  | register => exact isFalse id
  | literal => exact isFalse id
  | pointer r off =>
    cases r <;> unfold LocalSlot <;> infer_instance

def LiteralSlot (off : Nat) : Prop :=
  (off = coefficientOffset ∨ off = exponentOffset ∨ off = sqrtMinusOneOffset) ∧ off % 8 = 0

instance (off : Nat) : Decidable (LiteralSlot off) := by unfold LiteralSlot; infer_instance

def PrefixSource : Argument → Prop
  | .literal off => LiteralSlot off
  | other => LocalSlot other

instance (a : Argument) : Decidable (PrefixSource a) := by
  cases a <;> unfold PrefixSource <;> infer_instance

def LocalStage (i : Fin fieldStages.size) : Prop :=
  i.val < 19 ∨ i.val = 20 ∨ i.val = 21

instance (i : Fin fieldStages.size) : Decidable (LocalStage i) := by
  unfold LocalStage
  infer_instance

set_option maxRecDepth 16000 in
theorem localStageSlots :
    ∀ i : Fin fieldStages.size, LocalStage i → let stage := stageAt i
      LocalSlot stage.destination ∧ PrefixSource (stage.argument .x0) ∧ stage.destination ≠ stage.argument .x0 ∧
      (stage.operation ≠ .freeze → PrefixSource (stage.argument .x1) ∧ stage.destination ≠ stage.argument .x1) := by
  decide +kernel

structure PrefixPlacement (base : BitVec 64) (s : State) : Prop where
  stackFits : (localSlots s).Valid
  stackAligned : s.sp.toNat % 16 = 0
  stackRead : ∀ p, (localSlots s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (localSlots s).Contains p → s.mem.canWrite p 1 = true
  baseAligned : base.toNat % 8 = 0
  literalFits : ∀ off, LiteralSlot off → (literalField base off).Valid
  literalRead : ∀ off, LiteralSlot off → ∀ p, (literalField base off).Contains p → s.mem.canRead p 1 = true
  stackLiteral : ∀ off, LiteralSlot off → (localSlots s).Disjoint (literalField base off)

theorem PrefixPlacement.localRegion {base : BitVec 64} {s : State} (g : PrefixPlacement base s)
    (off : Nat) (align : off % 32 = 0) (fit : off + 32 ≤ 352) :
    (localField s off).Valid ∧ (localField s off).base.toNat % 8 = 0 ∧
    ∀ p, (localField s off).Contains p → (localSlots s).Contains p ∧
        s.mem.canRead p 1 = true ∧ s.mem.canWrite p 1 = true := by
  have stack8 : s.sp.toNat % 8 = 0 := by have := g.stackAligned; omega
  refine ⟨slice_valid g.stackFits fit (by decide), ?_, ?_⟩
  · apply alignedOffset _ _ stack8
    rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    omega
  · intro p here
    have inside := slice_inside g.stackFits fit (by decide) p here
    exact ⟨inside, g.stackRead p inside, g.stackWrite p inside⟩

theorem PrefixPlacement.localsDisjoint {base : BitVec 64} {s : State} (g : PrefixPlacement base s)
    (a b : Nat) (aAlign : a % 32 = 0) (bAlign : b % 32 = 0) (aFit : a + 32 ≤ 352) (bFit : b + 32 ≤ 352)
    (different : a ≠ b) : (localField s a).Disjoint (localField s b) := by
  by_cases before : a < b
  · exact disjointSlices g.stackFits aFit bFit (by decide) (by decide) (by omega)
  · intro p both
    exact disjointSlices g.stackFits bFit aFit (by decide) (by decide) (by omega) p ⟨both.2, both.1⟩


theorem localSlot_shape {arg : Argument} (h : LocalSlot arg) :
    ∃ off, arg = .pointer .sp off ∧ off % 32 = 0 ∧ off + 32 ≤ 352 := by
  cases arg with
  | register | literal => contradiction
  | pointer r off =>
    cases r
    all_goals first | exact ⟨off, rfl, h⟩ | contradiction

theorem PrefixPlacement.localArgument {base : BitVec 64} {s : State} (g : PrefixPlacement base s)
    {a : Argument} (localArg : LocalSlot a) :
    let r := fieldRegion (a.address base s)
    r.Valid ∧ r.base.toNat % 8 = 0 ∧
    ∀ p, r.Contains p → (localSlots s).Contains p ∧
      s.mem.canRead p 1 = true ∧ s.mem.canWrite p 1 = true := by
  obtain ⟨off, rfl, aligned, fit⟩ := localSlot_shape localArg
  exact g.localRegion off aligned fit

theorem prefixSource_shape {a : Argument} (h : PrefixSource a) :
    LocalSlot a ∨ ∃ off, a = .literal off ∧ LiteralSlot off := by
  cases a with
  | literal off => exact .inr ⟨off, rfl, h⟩
  | register | pointer => exact .inl h

theorem PrefixPlacement.sourceArgument {base : BitVec 64} {s : State} (g : PrefixPlacement base s)
    {a : Argument} (source : PrefixSource a) :
    let r := fieldRegion (a.address base s)
    r.Valid ∧ r.base.toNat % 8 = 0 ∧ ∀ p, r.Contains p → s.mem.canRead p 1 = true := by
  rcases prefixSource_shape source with stack | ⟨off, rfl, literal⟩
  · obtain ⟨valid, aligned, grants⟩ := g.localArgument stack
    exact ⟨valid, aligned, fun p inside => (grants p inside).2.1⟩
  · refine ⟨g.literalFits off literal, alignedOffset _ _ g.baseAligned ?_, g.literalRead off literal⟩
    rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    exact literal.2

theorem PrefixPlacement.separateArguments {base : BitVec 64} {s : State} (g : PrefixPlacement base s)
    {a b : Argument} (dest : LocalSlot a) (src : PrefixSource b) (distinct : a ≠ b) :
    (fieldRegion (a.address base s)).Disjoint (fieldRegion (b.address base s)) := by
  obtain ⟨d, rfl, dAlign, dFit⟩ := localSlot_shape dest
  rcases prefixSource_shape src with srcLocal | ⟨off, rfl, literal⟩
  · obtain ⟨o, rfl, oAlign, oFit⟩ := localSlot_shape srcLocal
    exact g.localsDisjoint d o dAlign oAlign dFit oFit
      (fun h => distinct (congrArg (Argument.pointer .sp) h))
  · intro p both
    exact g.stackLiteral off literal p ⟨((g.localRegion d dAlign dFit).2.2 p both.1).1, both.2⟩

def leftRegion (s : State) : Region := fieldRegion (s.readReg64 .x0)
def rightRegion (s : State) : Region := fieldRegion (s.readReg64 .x1)
def binaryResultRegion (s : State) : Region := fieldRegion (s.readReg64 .x2)

structure BinaryOperands (s : State) : Prop where
  leftFits : (leftRegion s).Valid
  rightFits : (rightRegion s).Valid
  resultFits : (binaryResultRegion s).Valid
  leftAligned : (leftRegion s).base.toNat % 8 = 0
  rightAligned : (rightRegion s).base.toNat % 8 = 0
  resultAligned : (binaryResultRegion s).base.toNat % 8 = 0
  separateLeft : (binaryResultRegion s).Disjoint (leftRegion s)
  separateRight : (binaryResultRegion s).Disjoint (rightRegion s)
  readLeft : ∀ p, (leftRegion s).Contains p → s.mem.canRead p 1 = true
  readRight : ∀ p, (rightRegion s).Contains p → s.mem.canRead p 1 = true
  writeResult : ∀ p, (binaryResultRegion s).Contains p → s.mem.canWrite p 1 = true

theorem binaryPrefixArguments {base : BitVec 64} {s : State} {i : Fin fieldStages.size}
    (g : PrefixPlacement base s) (stage : LocalStage i) (binary : (stageAt i).operation ≠ .freeze)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC) :
    BinaryOperands (enterField i s) ∧
    ∀ p, (binaryResultRegion (enterField i s)).Contains p → (localSlots s).Contains p := by
  let d := stageAt i
  let u := enterField i s
  obtain ⟨dst, left, leftDiff, both⟩ := localStageSlots i stage
  obtain ⟨right, rightDiff⟩ := both binary
  obtain ⟨lReg, rReg, dstReg⟩ := stageArgument_bindings i base s pc
  have resultAddr : u.readReg64 .x2 = (d.destination).address base s := by
    simpa only [d, FieldStage.destination, if_neg binary] using dstReg binary
  have l : leftRegion u = fieldRegion ((d.argument .x0).address base s) := congrArg fieldRegion lReg
  have r : rightRegion u = fieldRegion ((d.argument .x1).address base s) := congrArg fieldRegion rReg
  have o : binaryResultRegion u = fieldRegion ((d.destination).address base s) := congrArg fieldRegion resultAddr
  have mem : u.mem = s.mem := (fieldStage_arguments_effect i base s pc).memory
  obtain ⟨lFit, lAlign, lRead⟩ := g.sourceArgument left
  obtain ⟨rFit, rAlign, rRead⟩ := g.sourceArgument right
  obtain ⟨oFit, oAlign, oRights⟩ := g.localArgument dst
  refine ⟨⟨l.symm ▸ lFit, r.symm ▸ rFit, o.symm ▸ oFit, l.symm ▸ lAlign, r.symm ▸ rAlign,
    o.symm ▸ oAlign, o.symm ▸ l.symm ▸ g.separateArguments dst left leftDiff,
    o.symm ▸ r.symm ▸ g.separateArguments dst right rightDiff, ?_, ?_, ?_⟩, ?_⟩
  · intro p inside
    exact mem.symm ▸ lRead p (l ▸ inside)
  · intro p inside
    exact mem.symm ▸ rRead p (r ▸ inside)
  · intro p inside
    exact mem.symm ▸ (oRights p (o ▸ inside)).2.2
  · intro p inside
    exact (oRights p (o ▸ inside)).1


end Crypto.Ed25519.PointDecode.ARM64
