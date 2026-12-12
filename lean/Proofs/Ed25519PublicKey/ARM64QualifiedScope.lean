import Proofs.Ed25519PublicKey.ARM64QualifiedDispatch
import Proofs.Ed25519Expand.ARM64Entry
import Proofs.Ed25519PointMul.ARM64Ambient
import Proofs.Ed25519PointEncode.ARM64FieldBorrow

set_option maxRecDepth 2048
namespace Crypto.Ed25519.PublicKey.ARM64.Qualified

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice stackRegion_aligned
  regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (stack_mask)
open Crypto.Ed25519.Expand.ARM64 (LinkProfile)
open Crypto.Ed25519.PointEncode.ARM64 (IncludedScope)

abbrev Word := BitVec 64

def entryRegion (base : Word) : Region := ⟨base, 112⟩
def basePointRegion (base : Word) : Region := ⟨base + 6160#64, 128⟩
def seedRegion (s : State) : Region := ⟨s.readReg64 .x0, 32⟩
def outputRegion (s : State) : Region := ⟨s.readReg64 .x1, 32⟩
def frame (s : State) : Region := stackRegion s.sp 1504

def rootStack (s : State) : Region := regionSlice (frame s) 1216 288
def expansionSlot (s : State) : Region := regionSlice (frame s) 1216 64
def scalarSlot (s : State) : Region := regionSlice (frame s) 1216 32
def pointSlot (s : State) : Region := regionSlice (frame s) 1280 128

def expandBase (base : Word) : Word := base + 832#64
def mulBase (base : Word) : Word := base + 2384#64
def encodeBase (base : Word) : Word := base + 3792#64

def expandText (base : Word) : Region := ⟨expandBase base, 156⟩
def hashClosure (profile : LinkProfile) (base : Word) : Region :=
  ⟨Crypto.Ed25519.Expand.ARM64.shaBase profile (expandBase base), 2352⟩

def mulShared (base : Word) (p : Word) : Prop :=
  (PointMul.ARM64.wrapperRegion (mulBase base)).Contains p ∨
  PointMul.ARM64.doubleCode (mulBase base) p ∨ PointMul.ARM64.addCode (mulBase base) p ∨
  (PointAdd.ARM64.coefficientRegion (PointMul.ARM64.addBase (mulBase base))).Contains p

def encodeShared (base : Word) (p : Word) : Prop :=
  (PointEncode.ARM64.encoderRegion (encodeBase base)).Contains p ∨
  (PointEncode.ARM64.powerRegion (encodeBase base)).Contains p ∨
  (PointEncode.ARM64.multiplyRegion (encodeBase base)).Contains p ∨
  (PointEncode.ARM64.freezeRegion (encodeBase base)).Contains p ∨
  (PointEncode.ARM64.exponentRegion (encodeBase base)).Contains p

def shared (profile : LinkProfile) (base : Word) (s : State) (p : Word) : Prop :=
  (entryRegion base).Contains p ∨ (seedRegion s).Contains p ∨ (basePointRegion base).Contains p ∨
  (expandText base).Contains p ∨ (hashClosure profile base).Contains p ∨ mulShared base p ∨
  encodeShared base p

def scope (profile : LinkProfile) (base : Word) (s : State) : BorrowScope where
  shared := shared profile base s
  exclusive p := (frame s).Contains p ∨ (outputRegion s).Contains p

structure Layout (profile : LinkProfile) (base : Word) (s : State) : Prop where
  enough : 1504 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  seedAligned : (seedRegion s).base.toNat % 8 = 0
  outputAligned : (outputRegion s).base.toNat % 8 = 0
  baseAligned : base.toNat % 8 = 0
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  seedValid : (seedRegion s).Valid
  outputValid : (outputRegion s).Valid
  expandValid : (expandText base).Valid
  hashValid : (hashClosure profile base).Valid
  expandExec : ∀ p, (expandText base).Contains p ∨
    (⟨Crypto.Ed25519.Expand.ARM64.shaBase profile (expandBase base), 1640⟩ : Region).Contains p →
      s.mem.canExec p 1 = true
  stackOutput : (frame s).Disjoint (outputRegion s)
  sharedSeparate : ∀ p, (scope profile base s).shared p → ¬(scope profile base s).exclusive p
  read : ∀ p, (scope profile base s).shared p ∨ (frame s).Contains p → s.mem.canRead p 1 = true
  write : ∀ p, (scope profile base s).exclusive p → s.mem.canWrite p 1 = true

theorem Layout.frameValid {profile base s} (layout : Layout profile base s) : (frame s).Valid :=
  stackRegion_valid s.sp 1504 layout.enough


def Layout.opening {profile base s} (layout : Layout profile base s)
    (entry : s.pc = base) (alive : s.status = .Running)
    (loaded : (program base).CodeLoaded s.mem) : Opening base s := by
  refine ⟨entry, alive, loaded, beq_iff_eq.mpr (stack_mask _ layout.stackAligned), ?_, ?_⟩
  · exact stack_mask _ (stackRegion_aligned s.sp 96 layout.stackAligned (by decide)
      (Nat.le_trans (by decide : 96 ≤ 1504) layout.enough))
  · intro i
    have within : 1408 + 8 * i.val + 8 ≤ 1504 := by have := i.isLt; omega
    have write := caller_region_write s.mem (frame s) layout.frameValid
      (fun p hp => layout.write p (.inl hp)) (1408 + 8 * i.val) 8 within
    have saved : (frame s).base + BitVec.ofNat 64 1408 = s.sp - 96#64 :=
      congrArg Region.base (stackRegion_slice s.sp 1504 1408 96 (by decide))
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, saved] at write
    exact write

theorem sliceInside {profile base s} (layout : Layout profile base s) {off bytes : Nat}
    (fits : off + bytes ≤ 1504) (p : Word) (slot : (regionSlice (frame s) off bytes).Contains p) :
    (frame s).Contains p :=
  regionSlice_inside (frame s) off bytes layout.frameValid fits p slot

private theorem expandRegions {profile base s entered} (bound : ExpandEntryABI base s entered) :
    let child := Crypto.Ed25519.Expand.ARM64.memory profile (expandBase base) entered
    child.frame = regionSlice (frame s) 0 1216 ∧ child.output = expansionSlot s ∧
      child.seed = seedRegion s := by
  let child := Crypto.Ed25519.Expand.ARM64.memory profile (expandBase base) entered
  have subframe : stackRegion entered.sp 1216 = regionSlice (frame s) 0 1216 := by
    rw [bound.sp, frame, stackRegion_slice _ _ _ _ (by decide)]
    unfold stackRegion
    rw [BitVec.sub_sub]
    rfl
  have temp : child.output = expansionSlot s := by
    change (⟨entered.readReg64 .x1, 64⟩ : Region) = _
    rw [bound.expanded]
    rw [expansionSlot, frame, stackRegion_slice _ _ _ _ (by decide)]
  have input : child.seed = seedRegion s := by
    change (⟨entered.readReg64 .x0, 32⟩ : Region) = _
    rw [bound.seed]
    rfl
  exact ⟨subframe, temp, input⟩

theorem expandIncluded {profile base s entered}
    (layout : Layout profile base s) (bound : ExpandEntryABI base s entered) :
    IncludedScope (Crypto.Ed25519.Expand.ARM64.memory profile (expandBase base) entered).scope
      (scope profile base s) := by
  let child := Crypto.Ed25519.Expand.ARM64.memory profile (expandBase base) entered
  obtain ⟨subframe, temp, input⟩ := @expandRegions profile base s entered bound
  have exclusive (p : Word) (h : child.scope.exclusive p) : (frame s).Contains p := by
    change child.output.Contains p ∨ child.frame.Contains p at h
    rw [temp, subframe] at h
    exact h.elim (sliceInside layout (by decide : 1216 + 64 ≤ 1504) p)
      (sliceInside layout (by decide : 0 + 1216 ≤ 1504) p)
  refine ⟨?_, fun p h => .inl (exclusive p h)⟩
  intro p h
  rcases h with (source | text | sha) | destination
  · rw [show (Crypto.Ed25519.Expand.ARM64.memory profile (expandBase base) entered).seed =
        seedRegion s from input] at source
    exact .inl (.inr (.inl source))
  · exact .inl (.inr (.inr (.inr (.inl text))))
  · exact .inl (.inr (.inr (.inr (.inr (.inl sha)))))
  · exact .inr (.inl (exclusive p destination))


theorem expandLayout {profile base s entered} (layout : Layout profile base s)
    (bound : ExpandEntryABI base s entered) :
    (Crypto.Ed25519.Expand.ARM64.memory profile (expandBase base) entered).Layout := by
  let child := Crypto.Ed25519.Expand.ARM64.memory profile (expandBase base) entered
  obtain ⟨subframe, temp, input⟩ := @expandRegions profile base s entered bound
  have frameIn (p : Word) (h : child.frame.Contains p) : (frame s).Contains p := by
    rw [subframe] at h
    exact sliceInside layout (by decide : 0 + 1216 ≤ 1504) p h
  have outputIn (p : Word) (h : child.output.Contains p) : (frame s).Contains p := by
    rw [temp] at h
    exact sliceInside layout (by decide : 1216 + 64 ≤ 1504) p h
  have seedIn (p : Word) (h : child.seed.Contains p) : (scope profile base s).shared p := by
    rw [input] at h
    exact .inr (.inl h)
  have textIn (p : Word) (h : child.text.Contains p) : (scope profile base s).shared p :=
    .inr (.inr (.inr (.inl h)))
  have shaIn (p : Word) (h : child.sha.Contains p) : (scope profile base s).shared p :=
    .inr (.inr (.inr (.inr (.inl h))))
  refine ⟨?_, ?_, ?_, layout.expandValid, layout.hashValid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show child.seed = seedRegion s from input]
    exact layout.seedValid
  · rw [show child.output = expansionSlot s from temp]
    exact regionSlice_valid _ _ _ layout.frameValid (by change _ ≤ 1504; decide)
  · rw [show child.frame = regionSlice (frame s) 0 1216 from subframe]
    exact regionSlice_valid _ _ _ layout.frameValid (by change _ ≤ 1504; decide)
  · intro p h
    exact ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left (by decide : 1640 ≤ 2352) _)⟩
  · exact fun p h => layout.sharedSeparate p (seedIn p h.1) (.inl (outputIn p h.2))
  · exact fun p h => layout.sharedSeparate p (seedIn p h.1) (.inl (frameIn p h.2))
  · intro p h
    have a := h.1
    have b := h.2
    rw [temp] at a
    rw [subframe] at b
    exact regionSlices_disjoint (frame s) 0 1216 1216 64 layout.frameValid
      (by decide) (by change _ ≤ 1504; decide) p ⟨b, a⟩
  · exact fun p h => layout.sharedSeparate p (textIn p h.2) (.inl (outputIn p h.1))
  · exact fun p h => layout.sharedSeparate p (shaIn p h.2) (.inl (outputIn p h.1))
  · exact fun p h => layout.sharedSeparate p (textIn p h.2) (.inl (frameIn p h.1))
  · exact fun p h => layout.sharedSeparate p (shaIn p h.2) (.inl (frameIn p h.1))

theorem expandGrants {profile base s entered} (layout : Layout profile base s)
    (bound : ExpandEntryABI base s entered) (perms : ∀ p, (scope profile base s).protected p → entered.mem.perm p = s.mem.perm p)
    (lazy : ∀ p, (scope profile base s).shared p ∨ (frame s).Contains p →
      entered.mem.isLazyFree p = s.mem.isLazyFree p) :
    Crypto.SHA512OneShot.PermissionView
      (Crypto.Ed25519.Expand.ARM64.memory profile (expandBase base) entered).policy entered.mem := by
  let child := Crypto.Ed25519.Expand.ARM64.memory profile (expandBase base) entered
  let view := Crypto.SHA512OneShot.memoryView child.policy entered.mem
  have childLayout := expandLayout layout bound
  have localPermissions := child.scoped childLayout entered.mem
  have inside := expandIncluded layout bound
  refine ⟨?_, ?_, ?_⟩
  · intro p readable
    have access : view.canRead p 1 = true := readable
    simp only [Arm64.Memory.canRead, Bool.and_eq_true] at access
    have bit := (allPerm_true_iff view (·.r) p 1).mp access.1 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at bit
    have localRead : (scope profile base s).shared p ∨ (frame s).Contains p := by
      obtain ⟨subframe, temp, input⟩ := @expandRegions profile base s entered bound
      rcases localPermissions.read p bit with (source | code | sha) | (dest | localFrame)
      · rw [show (Crypto.Ed25519.Expand.ARM64.memory profile (expandBase base) entered).seed =
            seedRegion s from input] at source
        exact .inl (.inr (.inl source))
      · exact .inl (.inr (.inr (.inr (.inl code))))
      · exact .inl (.inr (.inr (.inr (.inr (.inl sha)))))
      · rw [temp] at dest
        exact .inr (sliceInside layout (by decide : 1216 + 64 ≤ 1504) p dest)
      · rw [subframe] at localFrame
        exact .inr (sliceInside layout (by decide : 0 + 1216 ≤ 1504) p localFrame)
    have granted := layout.read p localRead
    have held : (scope profile base s).protected p := localRead.imp id (fun h => .inl h)
    simpa only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      perms p held, lazy p localRead] using granted
  · intro p writable
    have bit : ((view.perm p).w && !(view.perm p).x) = true := by
      simpa [Arm64.Memory.canWrite, Arm64.Memory.allPerm] using
        (show view.canWrite p 1 = true from writable)
    have localWrite := inside.exclusiveInside p (localPermissions.write p bit)
    have granted := layout.write p localWrite
    simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, perms p (.inr localWrite)] using granted
  · intro p executable
    have bit : (view.perm p).x = true := by
      simpa [Arm64.Memory.canExec, Arm64.Memory.allPerm] using
        (show view.canExec p 1 = true from executable)
    rw [show view.perm p = child.policy p from child.viewPerm entered.mem p] at bit
    have allowed : child.text.Contains p ∨ child.shaText.Contains p := by
      unfold Crypto.Ed25519.Expand.Memory.policy at bit
      split at bit
      next h => exact h
      repeat' split at bit
      all_goals simp [Arm64.Perm.rw, Arm64.Perm.ro] at bit
    have granted := layout.expandExec p allowed
    have held : (scope profile base s).protected p := .inl
      (allowed.elim (fun h => .inr (.inr (.inr (.inl h))))
        (fun h => .inr (.inr (.inr (.inr (.inl (childLayout.shaTextInside p h)))))))
    simpa only [Arm64.Memory.canExec, Arm64.Memory.allPerm, perms p held] using granted

theorem mulRegions {base s before entered} (args : MulArguments base before entered)
    (stack : before.sp = s.sp - 288#64) :
    PointMul.ARM64.stackRegion entered = regionSlice (frame s) 0 1216 ∧
    PointMul.ARM64.outputPoint entered = pointSlot s ∧
    PointMul.ARM64.inputScalar entered = scalarSlot s ∧
    PointMul.ARM64.inputPoint entered = basePointRegion base := by
  have subframe : PointMul.ARM64.stackRegion entered = regionSlice (frame s) 0 1216 := by
    unfold PointMul.ARM64.stackRegion
    rw [args.stack, stack, frame, stackRegion_slice _ _ _ _ (by decide), BitVec.sub_sub]
    rfl
  have temp : PointMul.ARM64.outputPoint entered = pointSlot s := by
    unfold PointMul.ARM64.outputPoint
    rw [args.result, stack, pointSlot, frame, stackRegion_slice _ _ _ _ (by decide)]
    congr 1
    bv_omega
  have scalar : PointMul.ARM64.inputScalar entered = scalarSlot s := by
    unfold PointMul.ARM64.inputScalar
    rw [args.scalar, stack, scalarSlot, frame, stackRegion_slice _ _ _ _ (by decide)]
  have point : PointMul.ARM64.inputPoint entered = basePointRegion base := by
    unfold PointMul.ARM64.inputPoint basePointRegion
    rw [args.point]
  exact ⟨subframe, temp, scalar, point⟩

theorem mulIncluded {profile base s before entered}
    (layout : Layout profile base s) (args : MulArguments base before entered)
    (stack : before.sp = s.sp - 288#64) :
    IncludedScope (PointMul.ARM64.borrow (mulBase base) entered) (scope profile base s) := by
  obtain ⟨subframe, temp, scalar, point⟩ := mulRegions args stack
  have writes (p : Word) (h : (PointMul.ARM64.borrow (mulBase base) entered).exclusive p) :
      (frame s).Contains p := by
    change (PointMul.ARM64.stackRegion entered).Contains p ∨ (PointMul.ARM64.outputPoint entered).Contains p at h
    rw [subframe, temp] at h
    exact h.elim (sliceInside layout (by decide : 0 + 1216 ≤ 1504) p)
      (sliceInside layout (by decide : 1280 + 128 ≤ 1504) p)
  refine ⟨?_, fun p h => .inl (writes p h)⟩
  intro p h
  rcases h with (wrapper | childDouble | childAdd | coefficient | a | b) | out
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl (.inl wrapper)))))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inl childDouble))))))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inl childAdd)))))))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inr coefficient)))))))))
  · rw [scalar] at a
    exact .inr (.inl (sliceInside layout (by decide : 1216 + 32 ≤ 1504) p a))
  · rw [point] at b
    exact .inl (.inr (.inr (.inl b)))
  · exact .inr (.inl (writes p out))

theorem encodeRegions {base s before entered} (args : EncodeArguments base before entered)
    (stack : before.sp = s.sp - 288#64) (destination : before.readReg64 .x19 = s.readReg64 .x1) :
    PointEncode.ARM64.stackRegion entered = regionSlice (frame s) 768 448 ∧
    PointEncode.ARM64.inputRegion entered = pointSlot s ∧
    PointEncode.ARM64.outputRegion entered = outputRegion s := by
  have subframe : PointEncode.ARM64.stackRegion entered = regionSlice (frame s) 768 448 := by
    unfold PointEncode.ARM64.stackRegion
    rw [args.stack, stack, frame, stackRegion_slice _ _ _ _ (by decide), BitVec.sub_sub]
    rfl
  have temp : PointEncode.ARM64.inputRegion entered = pointSlot s := by
    unfold PointEncode.ARM64.inputRegion
    rw [args.point, stack, pointSlot, frame, stackRegion_slice _ _ _ _ (by decide)]
    congr 1
    bv_omega
  have result : PointEncode.ARM64.outputRegion entered = outputRegion s := by
    unfold PointEncode.ARM64.outputRegion outputRegion
    rw [args.result, destination]
  exact ⟨subframe, temp, result⟩

theorem encodeIncluded {profile base s before entered}
    (layout : Layout profile base s) (args : EncodeArguments base before entered)
    (stack : before.sp = s.sp - 288#64) (destination : before.readReg64 .x19 = s.readReg64 .x1) :
    IncludedScope (PointEncode.ARM64.borrow (encodeBase base) entered) (scope profile base s) := by
  obtain ⟨subframe, temp, result⟩ := encodeRegions args stack destination
  have writes (p : Word) (h : (PointEncode.ARM64.borrow (encodeBase base) entered).exclusive p) :
      (scope profile base s).exclusive p := by
    change (PointEncode.ARM64.stackRegion entered).Contains p ∨ (PointEncode.ARM64.outputRegion entered).Contains p at h
    rw [subframe, result] at h
    exact h.elim (fun inFrame => .inl (sliceInside layout (by decide : 768 + 448 ≤ 1504) p inFrame)) Or.inr
  refine ⟨?_, writes⟩
  intro p h
  have asShared (child : encodeShared base p) : (scope profile base s).protected p :=
    .inl (.inr (.inr (.inr (.inr (.inr (.inr child))))))
  rcases h with (encoder | power | mul | freeze | exponent | point) | out
  · exact asShared (.inl encoder)
  · exact asShared (.inr (.inl power))
  · exact asShared (.inr (.inr (.inl mul)))
  · exact asShared (.inr (.inr (.inr (.inl freeze))))
  · exact asShared (.inr (.inr (.inr (.inr exponent))))
  · rw [temp] at point
    exact .inr (.inl (sliceInside layout (by decide : 1280 + 128 ≤ 1504) p point))
  · exact .inr (writes p out)

end Crypto.Ed25519.PublicKey.ARM64.Qualified
