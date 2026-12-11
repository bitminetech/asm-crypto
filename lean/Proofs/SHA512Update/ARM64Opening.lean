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

theorem opened_effect {base s} (g : Opening base s) : opened s = enteredState s 112#64 := by
  have aligned := subAligned s.sp 112 (by have := g.stackSpace; omega) (by decide) (beq_iff_eq.mp g.aligned)
  apply enter_code s _ g.aligned aligned
  intro i
  change s.mem.canWrite ((saveArea s).base + BitVec.ofNat 64 (8 * i.val)) 8 = true
  rw [savedBase, BitVec.add_assoc, ← show BitVec.ofNat 64 640 = 640#64 from rfl, ← BitVec.ofNat_add]
  exact caller_region_write _ _ g.frameValid g.stackWrite _ _ (by
    change 640 + (8 * i.val) + 8 ≤ 752
    have := i.isLt
    omega)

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

end Crypto.SHA512Update.ARM64
