import Proofs.Ed25519Sign.X86PointAdmission
import Proofs.Ed25519Sign.X86PointReplay
import Proofs.Ed25519PointMul.X86Paired

namespace Crypto.Ed25519.Sign.X86_64.Multiply

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PointMul.X86_64
  (Call SamePublic SerialResult serialPairedResult borrow textFootprint stackRegion outputRegion scalarRegion inputRegion
    scalarAt shared)
open Crypto.Ed25519.PointAdd.X86_64 (pointAt)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open private based adr lea_based lea_relative from Proofs.Ed25519Sign.X86Stages

set_option maxRecDepth 12000

theorem EntryInput.dispatchMultiply {profile base scope initial}
    (c : X86_64.EntryInput profile base scope initial) (slot : Slot) {s : Cpu} {prior : List Event}
    (front : Replay scope initial prior s)
    (stack : s.regs.get .rsp = initial.regs.get .rsp - 536#64)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage)) (live : s.ms = none)
    (text : Text base scope initial c.physical) :
    Replay scope s (dispatchTrace slot.stage base (s.regs.get .rsp)) (childEntry slot.stage s) ∧
      (childEntry slot.stage s).mem.readSize .q ((childEntry slot.stage s).regs.get .rsp) =
        base + BitVec.ofNat 64 (stageSite slot.stage + 5) := by
  have root : loaded image base s := by
    intro j fits
    have there := caller_region_contains_offset _ c.rootValid j fits
    exact (congrArg UInt8.ofBitVec (front.frame _ (c.sharedStable _ (c.rootOwned _ there)))).trans (c.rootImage j fits)
  have target : canonical (address base) = true := c.canonical _ (.inl (text.owned _ (.inl
    ⟨0, by decide +kernel, (BitVec.add_zero _).symm⟩)))
  have loc : base + BitVec.ofNat 64 (stageTarget slot.stage) = address base := by cases slot <;> rfl
  have d := dispatch_replay slot.stage pc live root c.ownsText (fun j fits => by
    rw [stack, BitVec.sub_sub]
    exact c.frameOwned _ (c.frameOffset 1168 8 j (by decide) fits)) (loc.symm ▸ target)
  exact ⟨d.1, d.2.2.2.1⟩

structure Completed {base : Val} (slot : Slot) (parent before after : Cpu) (c : Call (address base)) : Prop where
  result : SerialResult c after
  pc : after.rip = base + BitVec.ofNat 64 (stageSite slot.stage + 5)
  live : after.ms = none
  stack : after.regs.get .rsp = before.regs.get .rsp
  saved : ∀ i : Fin 6, after.regs.get (savedReg i) = before.regs.get (savedReg i)
  workingFrame : ∀ p, ¬(regionSlice (frame parent) 8 1160).Contains p →
    ¬(regionSlice (frame parent) 1528 128).Contains p → after.mem.read p = c.cpu.mem.read p

private theorem setup_saved (slot : Slot) (base : Val) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage)) (live : s.ms = none)
    (target : canonical (address base) = true) (i : Fin 6) :
    (childEntry slot.stage s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  have loc : childBase base slot.stage = address base := by cases slot <;> rfl
  rw [child_dispatch_model slot.stage base s pc live (loc.symm ▸ target)]
  cases slot <;> fin_cases i <;>
    simp (config := {decide := true}) [Slot.stage, stageSetup, Crypto.ChaCha20.X86_64.execute,
      lea_based, lea_relative, live, savedReg, Regs.get_set_ne]

set_option maxHeartbeats 3600000 in
theorem pairedChild {profile base scope initial other}
    (a : X86_64.EntryInput profile base scope initial)
    (b : X86_64.EntryInput profile base scope other)
    (slot : Slot) (s t : Cpu)
    (stackS : s.regs.get .rsp = initial.regs.get .rsp - 536#64)
    (stackT : t.regs.get .rsp = other.regs.get .rsp - 536#64)
    (pub : s.regs.get .rsp = t.regs.get .rsp)
    (pcS : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage))
    (pcT : t.rip = base + BitVec.ofNat 64 (stageStart slot.stage))
    (liveS : s.ms = none) (liveT : t.ms = none)
    (target : canonical (address base) = true)
    (returnS : (childEntry slot.stage s).mem.readSize .q ((childEntry slot.stage s).regs.get .rsp) =
      base + BitVec.ofNat 64 (stageSite slot.stage + 5))
    (returnT : (childEntry slot.stage t).mem.readSize .q ((childEntry slot.stage t).regs.get .rsp) =
      base + BitVec.ofNat 64 (stageSite slot.stage + 5))
    (textS : Text base scope (childEntry slot.stage s) a.physical)
    (textT : Text base scope (childEntry slot.stage t) b.physical)
    (pointS : BasePoint base scope (childEntry slot.stage s) a.physical)
    (pointT : BasePoint base scope (childEntry slot.stage t) b.physical) :
    let lhs := childCall a slot s stackS pcS liveS target returnS textS pointS
    let rhs := childCall b slot t stackT pcT liveT target returnT textT pointT
    ∃ u v events, Replay scope lhs.cpu events u ∧ Replay scope rhs.cpu events v ∧
      events.length ≤ 878691 ∧ Completed slot initial s u lhs ∧ Completed slot other t v rhs := by
  dsimp only
  let lhs := childCall a slot s stackS pcS liveS target returnS textS pointS
  let rhs := childCall b slot t stackT pcT liveT target returnT textT pointT
  obtain ⟨_, spS, _, scalS, inS, outS⟩ := dispatch_shape slot base s pcS liveS target
  obtain ⟨_, spT, _, scalT, inT, outT⟩ := dispatch_shape slot base t pcT liveT target
  have common : SamePublic lhs rhs := by
    refine ⟨spS.trans (pub ▸ spT.symm), ?_, inS.trans inT.symm, ?_, returnS.trans returnT.symm⟩
    · change (childEntry slot.stage s).regs.get .rdi = (childEntry slot.stage t).regs.get .rdi
      rw [scalS, scalT, pub]
    · change (childEntry slot.stage s).regs.get .rdx = (childEntry slot.stage t).regs.get .rdx
      rw [outS, outT, pub]
  obtain ⟨u, v, events, runS, runT, count, endS, endT⟩ := serialPairedResult common
  have admittedS := borrow_refines a slot s stackS pcS liveS target textS pointS
  have admittedT := borrow_refines b slot t stackT pcT liveT target textT pointT
  have widen {subs : BorrowScope} {auth : Authority} (rights : ScopedAuthority subs auth)
      (protectedBytes : ∀ p, subs.protected p → scope.protected p)
      (write : ∀ p, subs.exclusive p → scope.exclusive p) : ScopedAuthority scope auth :=
    ⟨fun p h => protectedBytes p (rights.read p h), fun p h => write p (rights.write p h),
      fun p h => protectedBytes p (rights.exec p h)⟩
  have replayS := Replay.ofPointMul runS (widen lhs.scoped admittedS.1 admittedS.2)
    (fun p h => .inl (textS.owned p h))
  have replayT := Replay.ofPointMul runT (widen rhs.scoped admittedT.1 admittedT.2)
    (fun p h => .inl (textT.owned p h))
  obtain ⟨privateS, _, _, _, destS⟩ := regions slot base initial s stackS pcS liveS target
  obtain ⟨privateT, _, _, _, destT⟩ := regions slot base other t stackT pcT liveT target
  refine ⟨u, v, events, replayS, replayT, count,
    ⟨endS, endS.pc.trans returnS, endS.live, ?_, fun i => (endS.saved i).trans (setup_saved slot base s pcS liveS target i), ?_⟩,
    ⟨endT, endT.pc.trans returnT, endT.live, ?_, fun i => (endT.saved i).trans (setup_saved slot base t pcT liveT target i), ?_⟩⟩
  · rw [endS.stack, show lhs.cpu.regs.get .rsp = _ from spS, BitVec.sub_add_cancel]
  · intro p bare out
    exact runS.keepsNonWritable p (fun h => h.2.elim (fun h => bare (privateS ▸ h)) (fun h => out (destS ▸ h)))
  · rw [endT.stack, show rhs.cpu.regs.get .rsp = _ from spT, BitVec.sub_add_cancel]
  · intro p bare out
    exact runT.keepsNonWritable p (fun h => h.2.elim (fun h => bare (privateT ▸ h)) (fun h => out (destT ▸ h)))

#print axioms pairedChild

end Crypto.Ed25519.Sign.X86_64.Multiply
