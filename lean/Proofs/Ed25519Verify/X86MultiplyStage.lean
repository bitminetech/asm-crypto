import Proofs.Ed25519Verify.X86ReductionStage
import Proofs.Ed25519Sign.X86PointMul

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (Event savedReg)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion_slice stackRegion_valid)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.Sign.X86_64 (Replay)
open Crypto.Ed25519.PointMul.X86_64
  (Call SamePublic SerialResult serialPairedResult borrow shared textFootprint stackRegion
    returnRegion scalarRegion inputRegion outputRegion coefficientRegion)
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.Ed25519.PointAdd.X86_64 (pointAt)
open Crypto.Ed25519.Sign.X86_64.Multiply (Text)

inductive MultiplySlot | basePoint | publicKey

def MultiplySlot.stage : MultiplySlot → Stage
  | .basePoint => .baseMul
  | .publicKey => .keyMul

def MultiplySlot.dest : MultiplySlot → Nat
  | .basePoint => 128
  | .publicKey => 256

def multiplyBase (base : Val) := Stage.baseMul.address base

/-- The signer has the same linked multiplication routine, coefficient and descendants. -/
def multiplySignBase (base : Val) := base - 0x170#64

theorem multiply_rebase (base : Val) :
    Crypto.Ed25519.Sign.X86_64.Multiply.address (multiplySignBase base) = multiplyBase base := by
  unfold multiplySignBase multiplyBase
  change base - 0x170#64 + 0x9f0#64 = base + 0x880#64
  bv_omega

def MultiplySlot.source (slot : MultiplySlot) (base : Val) (s : Cpu) : Region :=
  match slot with
  | .basePoint => ⟨base + 0x1ae8#64, 128⟩
  | .publicKey => ⟨s.regs.get .rsp, 128⟩

def MultiplySlot.scalar (slot : MultiplySlot) (s : Cpu) : Region :=
  match slot with
  | .basePoint => ⟨s.regs.get .r12 + 32#64, 32⟩
  | .publicKey => ⟨s.regs.get .rsp + 448#64, 32⟩

theorem multiplyRegions {slot : MultiplySlot} {base : Val} {root s t : Cpu} (call : EnteredStage slot.stage base s t)
    (outerSP : s.regs.get .rsp = root.regs.get .rsp - 664#64) :
    stackRegion t = regionSlice (frame root) 8 1160 ∧
    returnRegion t = regionSlice (frame root) 1168 8 ∧
    scalarRegion t = slot.scalar s ∧ inputRegion t = slot.source base s ∧
    outputRegion t = regionSlice (frame root) (1176 + slot.dest) 128 := by
  let sp := root.regs.get .rsp
  have slice (off len : Nat) (within : off ≤ 1840) :
      regionSlice (frame root) off len = ⟨sp - BitVec.ofNat 64 (1840 - off), len⟩ :=
    stackRegion_slice _ _ _ _ within
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [stackRegion, call.sp, outerSP, slice 8 1160 (by decide), BitVec.sub_sub, BitVec.sub_sub]
    rfl
  · rw [returnRegion, call.sp, outerSP, slice 1168 8 (by decide), BitVec.sub_sub]
    rfl
  · have scalar := congrArg Prod.fst call.args
    cases slot <;> simp only [scalarRegion, MultiplySlot.scalar] <;> exact congrArg (fun p => (⟨p, 32⟩ : Region)) scalar
  · have input := congrArg (fun a => a.2.1) call.args
    cases slot <;> simp only [inputRegion, MultiplySlot.source] <;> exact congrArg (fun p => (⟨p, 128⟩ : Region)) input
  · have output : t.regs.get .rdx = s.regs.get .rsp + BitVec.ofNat 64 slot.dest := by
      cases slot <;> exact congrArg (fun a => a.2.2.1) call.args
    rw [outputRegion, output, outerSP, slice _ _ (by cases slot <;> decide)]
    congr 1
    cases slot
    · change sp - 664#64 + 128#64 = sp - 536#64
      bv_omega
    · change sp - 664#64 + 256#64 = sp - 408#64
      bv_omega

structure MulArgument (scope : BorrowScope) (physical : Authority) (root : Cpu)
    (destination location : Region) : Prop where
  fits : location.Valid
  owned : ∀ p, location.Contains p → scope.protected p
  read : ∀ p, location.Contains p → physical.readable p
  stack : (regionSlice (frame root) 8 1160).Disjoint location
  output : destination.Disjoint location

structure MultiplyStage (slot : MultiplySlot) (base : Val) (scope : BorrowScope)
    (root before child : Cpu) (physical : Authority) : Prop where
  frameInput : FrameInput scope root physical
  call : EnteredStage slot.stage base before child
  outerSP : before.regs.get .rsp = root.regs.get .rsp - 664#64
  returnCanon : canonical (slot.stage.continuation base) = true
  text : Text (multiplySignBase base) scope child physical
  point : MulArgument scope physical root (regionSlice (frame root) (1176 + slot.dest) 128) (slot.source base before)
  scalar : MulArgument scope physical root (regionSlice (frame root) (1176 + slot.dest) 128) (slot.scalar before)
  formed : WellFormed (pointAt child (slot.source base before).base)

private theorem MultiplyStage.scopeRefines {slot base scope root before child physical}
    (r : MultiplyStage slot base scope root before child physical) :
    (∀ p, (borrow (multiplyBase base) child).protected p → scope.protected p) ∧
    (∀ p, (borrow (multiplyBase base) child).exclusive p → scope.exclusive p) := by
  obtain ⟨work, link, scalar, source, out⟩ := multiplyRegions r.call r.outerSP
  have owned (off n : Nat) (fit : off + n ≤ 1840) (p : Val)
      (h : (regionSlice (frame root) off n).Contains p) : scope.exclusive p :=
    r.frameInput.own p (regionSlice_inside _ _ _ (stackRegion_valid _ _ r.frameInput.space) fit p h)
  have write (p : Val) (h : (borrow (multiplyBase base) child).exclusive p) : scope.exclusive p := by
    rcases h with h | h
    · exact owned 8 1160 (by decide) p (work ▸ h)
    · exact owned _ _ (by cases slot <;> decide) p (out ▸ h)
  refine ⟨?_, write⟩
  intro p h
  rcases h with (text | coefficient | ret | sc | pt) | writable
  · exact .inl (r.text.owned p (multiply_rebase base ▸ text))
  · exact .inl (r.text.coefficientOwned p (multiply_rebase base ▸ coefficient))
  · exact .inr (owned 1168 8 (by decide) p (link ▸ ret))
  · exact r.scalar.owned p (scalar ▸ sc)
  · exact r.point.owned p (source ▸ pt)
  · exact .inr (write p writable)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
def MultiplyStage.native {slot base scope root before child physical}
    (r : MultiplyStage slot base scope root before child physical) : Call (multiplyBase base) := by
  have g := multiplyRegions r.call r.outerSP
  let text := r.text
  have reb := multiply_rebase base
  have spEq : child.regs.get .rsp = root.regs.get .rsp - 672#64 := by
    rw [r.call.sp, r.outerSP, BitVec.sub_sub]
    rfl
  have frameValid : (frame root).Valid := stackRegion_valid _ _ r.frameInput.space
  have frameIn (off n : Nat) (fit : off + n ≤ 1840) (p : Val)
      (h : (regionSlice (frame root) off n).Contains p) : (frame root).Contains p :=
    regionSlice_inside _ _ _ frameValid fit p h
  have workFit : 8 + 1160 ≤ 1840 := by decide
  have linkFit : 1168 + 8 ≤ 1840 := by decide
  have outFit : 1176 + slot.dest + 128 ≤ 1840 := by cases slot <;> decide
  have away (off n : Nat) (fit : off+n ≤ 1840) (p : Val)
      (h : (regionSlice (frame root) off n).Contains p) (shared : scope.shared p) : False :=
    r.frameInput.separate p shared (r.frameInput.own p (frameIn off n fit p h))
  have workShared : ∀ p, (stackRegion child).Contains p → ¬ shared (multiplyBase base) child p := by
    intro p h borrowed
    have hit : (regionSlice (frame root) 8 1160).Contains p := g.1 ▸ h
    rcases borrowed with code | coeff | link | scalar | point
    · exact away _ _ workFit p hit (text.owned p (reb ▸ code))
    · exact away _ _ workFit p hit (text.coefficientOwned p (reb ▸ coeff))
    · exact regionSlices_disjoint _ 8 1160 1168 8 frameValid (by decide) linkFit p ⟨hit, g.2.1 ▸ link⟩
    · exact r.scalar.stack p ⟨hit, g.2.2.1 ▸ scalar⟩
    · exact r.point.stack p ⟨hit, g.2.2.2.1 ▸ point⟩
  have outShared : ∀ p, (outputRegion child).Contains p → ¬ shared (multiplyBase base) child p := by
    intro p h borrowed
    have hit : (regionSlice (frame root) (1176 + slot.dest) 128).Contains p := g.2.2.2.2 ▸ h
    rcases borrowed with code | coeff | link | scalar | point
    · exact away _ _ outFit p hit (text.owned p (reb ▸ code))
    · exact away _ _ outFit p hit (text.coefficientOwned p (reb ▸ coeff))
    · exact regionSlices_disjoint _ 1168 8 (1176+slot.dest) 128 frameValid (by omega) outFit p ⟨g.2.1 ▸ link, hit⟩
    · exact r.scalar.output p ⟨hit, g.2.2.1 ▸ scalar⟩
    · exact r.point.output p ⟨hit, g.2.2.2.1 ▸ point⟩
  have spNat : (child.regs.get .rsp).toNat = (root.regs.get .rsp).toNat - 672 := by
    rw [spEq, BitVec.toNat_sub_of_le (show 672#64 ≤ root.regs.get .rsp from by
      change 672 ≤ (root.regs.get .rsp).toNat
      have h := r.frameInput.space
      omega)]
    rfl
  refine {
    cpu := child
    auth := physical
    entry := ?_
    live := r.call.live
    text := reb ▸ text.loaded
    exec := fun p h => text.executable p (reb ▸ h)
    wrapperFits := reb ▸ text.wrapperValid
    addFits := reb ▸ text.addValid
    doubleFits := reb ▸ text.doubleValid
    addFieldFits := fun op => reb ▸ text.addFields op
    doubleFieldFits := fun op => reb ▸ text.doubleFields op
    coefficientFits := reb ▸ text.coefficientValid
    inputFits := g.2.2.2.1 ▸ r.point.fits
    scalarFits := g.2.2.1 ▸ r.scalar.fits
    outputFits := g.2.2.2.2 ▸ regionSlice_valid _ _ _ frameValid outFit
    returnFits := g.2.1 ▸ regionSlice_valid _ _ _ frameValid linkFit
    stackFits := by rw [spNat]; have h := r.frameInput.space; omega
    stackAligned := by rw [spNat]; have h := r.frameInput.space; have j := r.frameInput.aligned; omega
    addAligned := reb ▸ text.align
    outputAligned := ?_
    returnPC := r.call.link ▸ r.returnCanon
    addresses := fun p h => r.frameInput.canonical p (r.scopeRefines.1 p h)
    stackShared := workShared
    outputShared := outShared
    stackOutput := ?_
    stackRead := fun p h => r.frameInput.read p (frameIn _ _ workFit p (g.1 ▸ h))
    stackWrite := fun p h => r.frameInput.write p (frameIn _ _ workFit p (g.1 ▸ h))
    returnRead := fun p h => r.frameInput.read p (frameIn _ _ linkFit p (g.2.1 ▸ h))
    inputRead := fun p h => r.point.read p (g.2.2.2.1 ▸ h)
    scalarRead := fun p h => r.scalar.read p (g.2.2.1 ▸ h)
    coefficientRead := fun p h => text.coefficientRead p (reb ▸ h)
    outputWrite := fun p h => r.frameInput.write p (frameIn _ _ outFit p (g.2.2.2.2 ▸ h))
    inputValid := g.2.2.2.1 ▸ r.formed
    coefficientLoaded := reb ▸ text.coefficientBytes
  }
  · exact r.call.address.trans (by cases slot <;> rfl)
  · rw [g.2.2.2.2]
    have slice : regionSlice (frame root) (1176 + slot.dest) 128 =
        ⟨root.regs.get .rsp - BitVec.ofNat 64 (1840 - (1176 + slot.dest)), 128⟩ :=
      stackRegion_slice (root.regs.get .rsp) 1840 (1176 + slot.dest) 128 (by cases slot <;> decide)
    rw [slice]
    have h := r.frameInput.space
    have a := r.frameInput.aligned
    cases slot
    · change ((root.regs.get .rsp - 536#64).toNat % 8) = 0
      rw [BitVec.toNat_sub_of_le (show 536#64 ≤ root.regs.get .rsp from by
        change 536 ≤ (root.regs.get .rsp).toNat
        omega)]
      change ((root.regs.get .rsp).toNat - 536) % 8 = 0
      omega
    · change ((root.regs.get .rsp - 408#64).toNat % 8) = 0
      rw [BitVec.toNat_sub_of_le (show 408#64 ≤ root.regs.get .rsp from by
        change 408 ≤ (root.regs.get .rsp).toNat
        omega)]
      change ((root.regs.get .rsp).toNat - 408) % 8 = 0
      omega
  · rw [g.1, g.2.2.2.2]
    exact regionSlices_disjoint _ 8 1160 (1176+slot.dest) 128 frameValid (by omega) outFit

structure MultiplyCompleted {slot base scope root before child physical}
    (r : MultiplyStage slot base scope root before child physical) (out : Cpu) : Prop where
  result : SerialResult r.native out
  pc : out.rip = slot.stage.continuation base
  stack : out.regs.get .rsp = before.regs.get .rsp
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = before.regs.get (savedReg i)
  frame : ∀ p, ¬(regionSlice (frame root) 8 1160).Contains p →
    ¬(regionSlice (frame root) (1176 + slot.dest) 128).Contains p →
    out.mem.read p = child.mem.read p

theorem multiply_pair {slot base scope root other s t u v left right}
    (a : MultiplyStage slot base scope root s u left)
    (b : MultiplyStage slot base scope other t v right)
    (sp : s.regs.get .rsp = t.regs.get .rsp)
    (signature : s.regs.get .r12 = t.regs.get .r12) :
    ∃ l r events, Replay scope u events l ∧ Replay scope v events r ∧
      events.length ≤ 878691 ∧ MultiplyCompleted a l ∧ MultiplyCompleted b r := by
  have arg1 : u.regs.get .rdi = v.regs.get .rdi := by
    change (args u).1 = (args v).1
    rw [congrArg Prod.fst a.call.args, congrArg Prod.fst b.call.args]
    cases slot <;> simp only [MultiplySlot.stage, Stage.args, sp, signature]
  have arg2 : u.regs.get .rsi = v.regs.get .rsi := by
    change (args u).2.1 = (args v).2.1
    rw [congrArg (fun x => x.2.1) a.call.args, congrArg (fun x => x.2.1) b.call.args]
    cases slot <;> simp only [MultiplySlot.stage, Stage.args, sp]
  have arg3 : u.regs.get .rdx = v.regs.get .rdx := by
    change (args u).2.2.1 = (args v).2.2.1
    rw [congrArg (fun x => x.2.2.1) a.call.args, congrArg (fun x => x.2.2.1) b.call.args]
    cases slot <;> simp only [MultiplySlot.stage, Stage.args, sp]
  have common : SamePublic a.native b.native :=
    ⟨by change u.regs.get .rsp = v.regs.get .rsp; rw [a.call.sp, b.call.sp, sp],
      arg1, arg2, arg3, a.call.link.trans b.call.link.symm⟩
  obtain ⟨l, r, events, ls, rs, cost, lr, rr⟩ := serialPairedResult common
  have widen {subs : BorrowScope} {auth : Authority} (rights : ScopedAuthority subs auth)
      (owned : ∀ p, subs.protected p → scope.protected p)
      (write : ∀ p, subs.exclusive p → scope.exclusive p) : ScopedAuthority scope auth :=
    ⟨fun p h => owned p (rights.read p h), fun p h => write p (rights.write p h),
      fun p h => owned p (rights.exec p h)⟩
  have replayA := Replay.ofPointMul ls (widen a.native.scoped a.scopeRefines.1 a.scopeRefines.2)
    (fun p h => .inl (a.text.owned p (multiply_rebase base ▸ h)))
  have replayB := Replay.ofPointMul rs (widen b.native.scoped b.scopeRefines.1 b.scopeRefines.2)
    (fun p h => .inl (b.text.owned p (multiply_rebase base ▸ h)))
  have ga := multiplyRegions a.call a.outerSP
  have gb := multiplyRegions b.call b.outerSP
  refine ⟨l, r, events, replayA, replayB, cost,
    ⟨lr, lr.pc.trans a.call.link, ?_, fun i => (lr.saved i).trans (a.call.saved i), ?_⟩,
    ⟨rr, rr.pc.trans b.call.link, ?_, fun i => (rr.saved i).trans (b.call.saved i), ?_⟩⟩
  · rw [lr.stack, show a.native.cpu.regs.get .rsp = _ from a.call.sp, BitVec.sub_add_cancel]
  · intro p work dest
    exact ls.keepsNonWritable p (fun h => h.2.elim
      (fun h => work (ga.1 ▸ h)) (fun h => dest (ga.2.2.2.2 ▸ h)))
  · rw [rr.stack, show b.native.cpu.regs.get .rsp = _ from b.call.sp, BitVec.sub_add_cancel]
  · intro p work dest
    exact rs.keepsNonWritable p (fun h => h.2.elim
      (fun h => work (gb.1 ▸ h)) (fun h => dest (gb.2.2.2.2 ▸ h)))

#print axioms multiply_pair

end Crypto.Ed25519.Verify.X86_64
