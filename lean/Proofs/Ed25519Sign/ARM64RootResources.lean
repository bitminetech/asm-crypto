import Proofs.Ed25519Sign.ARM64RootExpand
import Proofs.Ed25519Sign.ARM64PointMulSchedule
import Proofs.Ed25519Sign.ARM64PointEncodeStage
import Proofs.Ed25519Sign.ARM64ReduceStage
import Proofs.Ed25519Sign.ARM64HashStage

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Ed25519.Hash.ARM64 (LinkProfile linkedProgram shaRegion)
open Crypto.Ed25519.PointMul.ARM64 (wrapperRegion doubleCode addCode)
open Crypto.HMACSHA256.ARM64 (savedRegister)

abbrev hashText (profile : LinkProfile) (base : Word) : Region :=
  ⟨base + 880#64, (linkedProgram profile (base + 880#64)).code.length⟩

structure RootInput (profile : LinkProfile) (base : Word) (scope : BorrowScope) (s : State)
    extends EntryInput profile base scope s where
  align : base.toNat % 8 = 0
  pointMul : Multiply.ChildImages (base + 2272#64) s.sp s.mem
  multiplyOwned : Multiply.LinkedFootprint scope (base + 2272#64)
  multiplySeparate : (localFrame s.sp).Disjoint (wrapperRegion (base + 2272#64))
  pointEncode : Encode.ChildImages base s.sp s.mem
  encodeOwned : ∀ p, Encode.imageBytes base p → scope.protected p
  encodeReturnSeparate : ∀ p, (rootText base).Contains p → ¬Encode.imageBytes base p
  point : Multiply.BasePoint base s.sp s.mem
  pointOwned : ∀ p, (Multiply.basePointRegion base).Contains p → scope.protected p
  reduction : Reduce.Images base s.sp s.mem
  reduceOwned : Reduce.Footprint scope base s.sp
  hash : HashLink profile (base + 880#64) s.sp s.mem
  hashTextValid : (hashText profile base).Valid
  hashTextSeparate : (localFrame s.sp).Disjoint (hashText profile base)
  counts : HashCounts base s.sp s.mem
  message : ByteList
  extent : Nat
  messageBytes : HashMessage s.mem (s.readReg64 .x1) s.sp message extent
  hashOwned : HashFootprint scope profile base s.sp (s.readReg64 .x1) extent
  signature : Scalar.Destination s.sp base (s.readReg64 .x2) s.mem
  signatureText : (⟨s.readReg64 .x2, 64⟩ : Region).Disjoint (rootText base)
  signatureOwned : ∀ p, (⟨s.readReg64 .x2, 64⟩ : Region).Contains p → scope.exclusive p

structure RootCursor (base : Word) (scope : BorrowScope) (initial s : State) (offset : Nat) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 offset
  live : s.status = .Running
  sp : s.sp = initial.sp - 576#64
  args : SavedArgs s (initial.readReg64 .x1) (initial.readReg64 .x2) (base + 5912#64)
  stack : HashStack initial.sp s.mem
  saves : ∀ i : Fin 12, s.mem.read64 (initial.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
    initial.readReg64 (savedRegister i.val)
  untouched : ∀ p, scope.protected p → ¬(localFrame initial.sp).Contains p → s.mem.cells p = initial.mem.cells p

namespace RootCursor

theorem afterExpansion {profile base scope initial s} (c : RootInput profile base scope initial)
    (done : Expanded c.toEntryInput s) : RootCursor base scope initial s 56 :=
  ⟨done.pc, done.live, done.sp, done.args, done.stack, done.saves, done.outside⟩

theorem cells {base scope initial s offset} (r : RootCursor base scope initial s offset) {region : Region}
    (owned : ∀ p, region.Contains p → scope.protected p) (apart : (localFrame initial.sp).Disjoint region) :
    ∀ p, region.Contains p → s.mem.cells p = initial.mem.cells p :=
  fun p hit => r.untouched p (owned p hit) (fun h => apart p ⟨h, hit⟩)

theorem textOwned {profile base scope initial} (c : RootInput profile base scope initial)
    (i : Nat) (fits : i < 300) : scope.protected (base + BitVec.ofNat 64 i) :=
  c.textOwned _ (caller_region_contains_offset _ c.textValid i fits)

private theorem textSize (base : Word) : (program base).code.length = 300 := by
  change (program 0#64).code.length = 300
  decide +kernel

theorem rootCode {profile base scope initial s offset} (c : RootInput profile base scope initial)
    (r : RootCursor base scope initial s offset) : (program base).CodeLoaded s.mem := by
  apply codeLoaded_of_cells c.code
  intro i fits
  rw [textSize] at fits
  exact r.cells c.textOwned c.textSeparate _ (caller_region_contains_offset _ c.textValid i fits)

def multiplyInput {profile base scope initial s slot} (c : RootInput profile base scope initial)
    (r : RootCursor base scope initial s (stageStart slot.stage)) : Multiply.Input slot base initial.sp scope s := by
  let stable : BorrowScope := ⟨fun p => scope.protected p ∧ ¬(localFrame initial.sp).Contains p, fun _ => False⟩
  have held : SameCellsOn stable.protected initial.mem s.mem := by
    intro p h
    rcases h with ⟨own, other⟩ | no
    · exact (r.untouched p own other).symm
    · exact no.elim
  have own : Multiply.LinkedFootprint stable (base + 2272#64) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun p hit => .inl ⟨c.multiplyOwned.root p hit, fun h => c.multiplySeparate p ⟨h, hit⟩⟩
    · exact fun p hit => .inl ⟨c.multiplyOwned.double p hit, fun h => c.pointMul.doubleSeparate p h hit⟩
    · exact fun p hit => .inl ⟨c.multiplyOwned.add p hit, fun h => c.pointMul.addSeparate p h hit⟩
    · exact fun p hit => .inl ⟨c.multiplyOwned.coefficient p hit, fun h => c.pointMul.coefficientSeparate p ⟨h, hit⟩⟩
  exact ⟨r.pc, r.live, r.sp, r.rootCode c, textOwned c, by have := c.align; omega, r.stack,
    c.pointMul.transfer own held, c.point.transfer (r.cells c.pointOwned c.point.disjoint),
    ⟨c.owned.stack, c.pointOwned, c.multiplyOwned⟩⟩

def encodeInput {profile base scope initial s slot} (c : RootInput profile base scope initial)
    (r : RootCursor base scope initial s (stageStart slot.stage))
    (formed : Crypto.Ed25519.PointEncode.WellFormed (Crypto.Ed25519.PointAdd.ARM64.pointAt s (s.sp + 352#64))) :
    Encode.Input slot base initial.sp scope s :=
  ⟨r.pc, r.live, r.sp, r.rootCode c, textOwned c, c.align, r.stack,
    c.pointEncode.transfer (fun p hit => r.untouched p (c.encodeOwned p hit)
      (fun h => c.pointEncode.separate p h hit)), formed, ⟨c.owned.stack, c.encodeOwned⟩,
    (fun p hit h => c.textSeparate p ⟨h, hit⟩), c.encodeReturnSeparate⟩

theorem reductionImages {profile base scope initial s offset} (c : RootInput profile base scope initial)
    (r : RootCursor base scope initial s offset) : Reduce.Images base initial.sp s.mem :=
  c.reduction.transferByRegion (fun t => r.cells (c.reduceOwned.text t) (c.reduction.stackText t))
    (r.cells c.reduceOwned.pool c.reduction.stackPool)

def reduceInput {profile base scope initial s slot} (c : RootInput profile base scope initial)
    (r : RootCursor base scope initial s (stageStart slot.stage)) : Reduce.Input slot base initial.sp scope s :=
  ⟨r.pc, r.live, r.sp, r.rootCode c, textOwned c, c.align, r.stack, r.reductionImages c, c.reduceOwned⟩

def scalarInput {profile base scope initial s slot} (c : RootInput profile base scope initial)
    (r : RootCursor base scope initial s (stageStart slot.stage)) :
    Scalar.Input slot base initial.sp (initial.readReg64 .x2) scope s := by
  have same := r.cells (fun p h => .inr (c.signatureOwned p h)) (fun p h => c.signature.frame p ⟨h.2, h.1⟩)
  have dest : Scalar.Destination initial.sp base (initial.readReg64 .x2) s.mem := by
    refine ⟨c.signature.valid, c.signature.aligned, ?_, c.signature.frame, c.signature.pool, c.signature.text⟩
    intro p h
    refine (canWrite_cells_eq _ _ p 1 ?_).trans (c.signature.write p h)
    intro i fit
    have zero : i = 0 := by omega
    subst i
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same p h
  exact ⟨r.pc, r.live, r.sp, r.args.modulus, r.args.signature, r.rootCode c, textOwned c, c.align, r.stack,
    r.reductionImages c, dest, c.reduceOwned, c.signatureOwned⟩

def hashInput {profile base scope initial s slot} (c : RootInput profile base scope initial)
    (r : RootCursor base scope initial s (stageStart slot.stage)) (prefixBytes : ByteArray)
    (width : prefixBytes.size = 8 * slot.words)
    (prefixAt : ∀ i : Fin prefixBytes.size,
      s.mem.read8 (s.sp + BitVec.ofNat 64 slot.prefixOffset + BitVec.ofNat 64 i.val) = prefixBytes[i.val]!.toBitVec) :
    HashStageInput slot profile base initial.sp scope s := by
  have counts := c.counts.transfer (fun k => r.cells (c.hashOwned.count k) (c.counts.separate k))
  have link := c.hash.transfer (r.cells c.hashOwned.wrapper c.hashTextSeparate) c.hashTextValid
    (r.cells c.hashOwned.sha c.hash.shaSeparate)
  have msg := c.messageBytes.transfer (r.cells c.hashOwned.descriptor c.messageBytes.separate)
  refine ⟨r.pc, r.live, r.sp, r.rootCode c, textOwned c, r.stack, counts, link, c.hashTextValid,
    c.message, c.extent, ?_, prefixBytes, width, prefixAt, ?_⟩
  · rw [r.args.message]
    exact msg
  · rw [r.args.message]
    exact c.hashOwned

end RootCursor

end Crypto.Ed25519.Sign.ARM64
