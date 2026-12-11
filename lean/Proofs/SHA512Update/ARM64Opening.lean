import Proofs.SHA512Update.ARM64Front
import Proofs.SHA512Blocks.ARM64OrdinaryUpdateFront
import Proofs.Ed25519PublicKey.ARM64AddressGeometry

namespace Crypto.SHA512Update.ARM64

open Crypto.Baseline (Region)
open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256.ARM64 (enter_code enteredState frameMem saveCode writeWords_outside)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_write)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath LinkedReplay subAligned)
open Crypto.SHA512Blocks.ARM64.Caller (update_frame updatePushed linkLocal)

def initialContext (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 200⟩
def initialFrame (s : Arm64.State) : Region := ⟨s.sp - 752#64, 752⟩
def saveArea (s : Arm64.State) : Region := ⟨s.sp - 112#64, 112⟩
def opened (s : Arm64.State) := updatePushed s

structure Opening (base : Word) (s : Arm64.State) : Prop where
  pc : s.pc = base
  text : (program base).CodeLoaded s.mem
  live : s.status = .Running
  aligned : s.spAligned = true
  stackSpace : 752 ≤ s.sp.toNat
  frameValid : (initialFrame s).Valid
  saveValid : (saveArea s).Valid
  ctxValid : (initialContext s).Valid
  separateContext : (initialContext s).Disjoint (saveArea s)
  stackWrite : ∀ p, (initialFrame s).Contains p → s.mem.canWrite p 1 = true
  front : FrontGrants s

private theorem savedBase (s : Arm64.State) :
    (saveArea s).base = (initialFrame s).base + 640#64 := by
  change s.sp - 112#64 = s.sp - 752#64 + 640#64
  bv_omega

theorem Opening.bottomAligned {base s} (g : Opening base s) :
    (s.sp - 112#64) &&& 15#64 = 0#64 :=
  subAligned s.sp 112 (by have := g.stackSpace; omega) (by decide) (beq_iff_eq.mp g.aligned)

theorem Opening.saveWords {base s} (g : Opening base s) :
    ∀ i : Fin 12, s.mem.canWrite (s.sp - 112#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  intro i
  change s.mem.canWrite ((saveArea s).base + BitVec.ofNat 64 (8 * i.val)) 8 = true
  rw [savedBase, BitVec.add_assoc, ← show BitVec.ofNat 64 640 = 640#64 from rfl, ← BitVec.ofNat_add]
  exact caller_region_write _ _ g.frameValid g.stackWrite _ _ (by
    change 640 + (8 * i.val) + 8 ≤ 752
    have := i.isLt
    omega)


theorem opened_effect {base s} (g : Opening base s) : opened s = enteredState s 112#64 :=
  enter_code s _ g.aligned g.bottomAligned g.saveWords

structure Opened (base : Word) (s t : Arm64.State) : Prop where
  path : LinkedPath s t
  pc : t.pc = base + 28#64
  text : (program base).CodeLoaded t.mem
  stack : t.sp = s.sp - 112#64
  context : t.readReg64 .x0 = s.readReg64 .x0
  descriptor : t.readReg64 .x1 = s.readReg64 .x1
  live : t.status = .Running
  grants : FrontGrants t
  outside : ∀ p, ¬(saveArea s).Contains p → t.mem.cells p = s.mem.cells p

theorem opened_replays {base s} (g : Opening base s) : Opened base s (opened s) := by
  have opened := opened_effect g
  have endLive : (ARM64.opened s).status = .Running := by rw [opened]; exact g.live
  have entryPC : s.pc = base + BitVec.ofNat 64 0 := by simpa using g.pc
  obtain ⟨_, native⟩ := fragment_replay update_frame.1 entryPC g.text endLive
  have allowed := checkStraightLine_permitted update_frame.1
  have path := LinkedReplay.from native (linkLocal allowed)
  have sPC : (ARM64.opened s).pc = base + 28#64 := by
    rw [opened]
    change s.pc + 28#64 = _
    rw [g.pc]
  have context : (ARM64.opened s).readReg64 .x0 = s.readReg64 .x0 := by rw [opened]; rfl
  have descriptor : (ARM64.opened s).readReg64 .x1 = s.readReg64 .x1 := by rw [opened]; rfl
  refine ⟨⟨_, path⟩, sPC, native.keeps_code allowed g.text, ?_, context, descriptor, endLive,
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [opened]; rfl
  · rw [descriptor]; exact path.keepsReadable _ _ g.front.offsetRead
  · rw [descriptor]; exact path.keepsReadable _ _ g.front.lengthRead
  · rw [context]; exact path.keepsReadable _ _ g.front.countRead
  · rw [context]; exact path.keepsWritable _ _ g.front.countWrite
  · intro p disjoint
    have far := caller_outside_delta _ g.saveValid p disjoint
    rw [opened]
    change (frameMem s 112#64).cells p = s.mem.cells p
    unfold frameMem
    exact writeWords_outside _ _ _ _ _ (by
      change 112 ≤ (p - (s.sp - 112#64)).toNat at far
      omega)

open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def described (s : Arm64.State) := front (opened s)

structure DescriptorPlacement (s : Arm64.State) : Prop where
  outsideOffset : ∀ i : Fin 8, ¬(saveArea s).Contains (s.readReg64 .x1 + 8#64 + BitVec.ofNat 64 i.val)
  outsideLength : ∀ i : Fin 8, ¬(saveArea s).Contains (s.readReg64 .x1 + 16#64 + BitVec.ofNat 64 i.val)

structure Described (base : Word) (s t : Arm64.State) : Prop where
  path : LinkedPath s t
  text : (program base).CodeLoaded t.mem
  live : t.status = .Running
  context : t.readReg64 .x19 = s.readReg64 .x0
  source : t.readReg64 .x20 = messageStart s
  remaining : t.readReg64 .x21 = messageCount s
  fillCount : t.readReg64 .x22 = fill s
  stack : t.sp = s.sp - 112#64
  total : t.mem.read64 (s.readReg64 .x0 + 64#64) = oldCount s + messageCount s
  cursor : t.pc = base + (if fill s = 0#64 then 148#64 else 64#64)

private theorem stableOffset {base s} (g : Opening base s) (d : DescriptorPlacement s) :
    (opened s).mem.read64 (s.readReg64 .x1 + 8#64) = s.mem.read64 (s.readReg64 .x1 + 8#64) := by
  apply read64_eq_of_cells
  intro i
  exact (opened_replays g).outside _ (d.outsideOffset i)

private theorem stableLength {base s} (g : Opening base s) (d : DescriptorPlacement s) :
    (opened s).mem.read64 (s.readReg64 .x1 + 16#64) = s.mem.read64 (s.readReg64 .x1 + 16#64) := by
  apply read64_eq_of_cells
  intro i
  exact (opened_replays g).outside _ (d.outsideLength i)

private theorem stableCount {base s} (g : Opening base s) :
    (opened s).mem.read64 (s.readReg64 .x0 + 64#64) = s.mem.read64 (s.readReg64 .x0 + 64#64) := by
  apply read64_eq_of_cells
  intro i
  apply (opened_replays g).outside
  intro hit
  have seen : (initialContext s).Contains (s.readReg64 .x0 + 64#64 + BitVec.ofNat 64 i.val) := by
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ g.ctxValid _ (by change 64 + i.val < 200; have := i.isLt; omega)
  exact g.separateContext _ ⟨seen, hit⟩

theorem opened_fill {base s} (g : Opening base s) : fill (opened s) = fill s := by
  unfold fill oldCount
  rw [(opened_replays g).context, stableCount g]

theorem described_replays {base s} (g : Opening base s) (d : DescriptorPlacement s) :
    Described base s (described s) := by
  have start := opened_replays g
  have view := front_effect (opened s) start.grants
  have old : oldCount (opened s) = oldCount s := by unfold oldCount; rw [start.context, stableCount g]
  have size : messageCount (opened s) = messageCount s := by unfold messageCount; rw [start.descriptor, stableLength g d]
  have offset : messageStart (opened s) = messageStart s := by unfold messageStart; rw [start.descriptor, stableOffset g d]
  have before : fill (opened s) = fill s := congrArg (· &&& 127#64) old
  obtain ⟨_, _, native, forms⟩ := front_replay (opened s) start.grants start.pc start.text start.live
  have trail := LinkedReplay.from native (linkLocal forms)
  refine ⟨start.path.trans ⟨_, trail⟩, trail.keepsCode start.text, view.status.trans start.live,
    view.context.trans start.context, view.source.trans offset, view.remaining.trans size, view.filled.trans before,
    view.stack.trans start.stack, ?_, ?_⟩
  · unfold described
    rw [view.memory, start.context, old, size]
    have stored := Crypto.HMACSHA256.ARM64.writeWords_word (opened s).mem (s.readReg64 .x0 + 64#64)
      (fun _ => oldCount s + messageCount s) 1 0 (by decide) (by decide)
    simpa only [Crypto.HMACSHA256.ARM64.writeWords, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero] using stored
  · unfold described
    rw [view.cursor, before, start.pc, BitVec.add_assoc]
    split <;> rfl

theorem described_cells {base s} (g : Opening base s) (p : Word)
    (save : ¬ (saveArea s).Contains p)
    (count : 8 ≤ (p - (s.readReg64 .x0 + 64#64)).toNat) :
    (described s).mem.cells p = s.mem.cells p := by
  have enter := opened_replays g
  have effect := front_effect (opened s) enter.grants
  unfold described
  rw [effect.memory, enter.context]
  have outside := writeWords_outside (opened s).mem (s.readReg64 .x0 + 64#64)
    (fun _ => oldCount (opened s) + messageCount (opened s)) 1 p count
  have same := outside.trans (enter.outside p save)
  simpa only [Crypto.HMACSHA256.ARM64.writeWords, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl,
    BitVec.add_zero] using same

end Crypto.SHA512Update.ARM64
