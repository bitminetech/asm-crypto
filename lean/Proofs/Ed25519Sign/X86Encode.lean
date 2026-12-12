import Proofs.Ed25519Sign.X86EncodeAdmission
import Proofs.Ed25519Sign.ReferenceBridge

namespace Crypto.Ed25519.Sign.X86_64.Encode

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event savedReg ObservedByte)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.PointEncode.X86_64
  (Call Invocation SamePublic EncoderResult serialPairedBounded instructionBound borrow stackRegion outputRegion
    inputRegion returnRegion pointAt)
open Crypto.Ed25519.PointEncode (WellFormed)
open Multiply (slice_members)
open private based adr lea_based lea_relative from Proofs.Ed25519Sign.X86Stages

set_option maxRecDepth 12000

private theorem setup_saved (slot : Slot) (base : Val) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage)) (live : s.ms = none)
    (target : canonical (address base) = true) (i : Fin 6) :
    (childEntry slot.stage s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  have loc : childBase base slot.stage = address base := by cases slot <;> rfl
  rw [child_dispatch_model slot.stage base s pc live (loc.symm ▸ target)]
  cases slot <;> fin_cases i <;>
    simp (config := {decide := true}) [Slot.stage, stageSetup, Crypto.ChaCha20.X86_64.execute,
      lea_based, live, savedReg, Regs.get_set_ne]

theorem childScoped {profile base scope initial s} (c : EntryInput profile base scope initial)
    (slot : Slot) (parentStack : s.regs.get .rsp = initial.regs.get .rsp - 536#64)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage)) (live : s.ms = none)
    (target : canonical (address base) = true)
    (returnWord : (childEntry slot.stage s).mem.readSize .q ((childEntry slot.stage s).regs.get .rsp) =
      base + BitVec.ofNat 64 (stageSite slot.stage + 5))
    (text : Text base scope c.physical (childEntry slot.stage s))
    (formed : WellFormed (pointAt (childEntry slot.stage s))) :
    ScopedAuthority scope (childCall c slot s parentStack pc live target returnWord text formed).borrowed := by
  let child := childCall c slot s parentStack pc live target returnWord text formed
  have g := regions slot base initial s parentStack pc live target
  have destFit : 1176 + slot.dest + 32 ≤ 1712 := by cases slot <;> decide
  have writes (p) (w : (borrow (address base) child.cpu).exclusive p) : scope.exclusive p := by
    rcases w with h | h
    · exact slice_members c 776 392 (by decide) p (g.1 ▸ h)
    · exact slice_members c _ 32 destFit p (g.2.2.2 ▸ h)
  have inside (p) (h : (borrow (address base) child.cpu).protected p) : scope.protected p := by
    rcases h with (h | h | h | h | h | h | h) | h
    · exact .inl (text.encoder.owned p h)
    · exact .inl (text.power.owned p h)
    · exact .inl (text.multiply.owned p (multiplier_layout base ▸ h))
    · exact .inl (text.freeze.owned p h)
    · exact .inl (text.expOwned p h)
    · exact .inr (slice_members c 1168 8 (by decide) p (g.2.1 ▸ h))
    · exact .inr (slice_members c 1528 128 (by decide) p (g.2.2.1 ▸ h))
    · exact .inr (writes p h)
  have rights := child.toInvocation.permissions
  exact ⟨fun p h => inside p (rights.read p h), fun p h => writes p (rights.write p h),
    fun p h => inside p (rights.exec p h)⟩

structure Completed {base : Val} (slot : Slot) (before after : Cpu) (c : Call (address base)) : Prop where
  result : EncoderResult c.toInvocation after
  pc : after.rip = base + BitVec.ofNat 64 (stageSite slot.stage + 5)
  live : after.ms = none
  stack : after.regs.get .rsp = before.regs.get .rsp
  saved : ∀ i : Fin 6, after.regs.get (savedReg i) = before.regs.get (savedReg i)
  memory : ∀ p, ¬(borrow (address base) c.cpu).exclusive p → after.mem.read p = c.cpu.mem.read p

theorem Completed.rfc {base slot before after} {c : Call (address base)}
    (done : Completed slot before after c) (scalar : Crypto.Reference.Ed25519SignRFC.Scalar)
    (product : Crypto.Ed25519.PointMul.Result scalar Crypto.Ed25519.PublicKey.basePointBytes
      (pointAt c.cpu) Crypto.Ed25519.PublicKey.basePointBytes_formed) :
    Crypto.Ed25519.FePow.X86_64.fieldAt after (outputRegion c.cpu).base =
      Crypto.Reference.Ed25519SignRFC.encodeMultiple scalar := by
  have h := done.result.bytes
  change Crypto.Ed25519.FePow.X86_64.fieldAt after (outputRegion c.cpu).base =
    (Crypto.Ed25519.PointEncode.reference (pointAt c.cpu)).2 at h
  rw [h, Crypto.Ed25519.Sign.point_encoding scalar (pointAt c.cpu) product]

set_option maxHeartbeats 4800000 in
theorem pairedChild {profile base scope initial other}
    (a : EntryInput profile base scope initial) (b : EntryInput profile base scope other)
    (slot : Slot) (s t : Cpu)
    (stackS : s.regs.get .rsp = initial.regs.get .rsp - 536#64)
    (stackT : t.regs.get .rsp = other.regs.get .rsp - 536#64)
    (pub : s.regs.get .rsp = t.regs.get .rsp)
    (pcS : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage))
    (pcT : t.rip = base + BitVec.ofNat 64 (stageStart slot.stage))
    (liveS : s.ms = none) (liveT : t.ms = none) (target : canonical (address base) = true)
    (returnS : (childEntry slot.stage s).mem.readSize .q ((childEntry slot.stage s).regs.get .rsp) =
      base + BitVec.ofNat 64 (stageSite slot.stage + 5))
    (returnT : (childEntry slot.stage t).mem.readSize .q ((childEntry slot.stage t).regs.get .rsp) =
      base + BitVec.ofNat 64 (stageSite slot.stage + 5))
    (textS : Text base scope a.physical (childEntry slot.stage s))
    (textT : Text base scope b.physical (childEntry slot.stage t))
    (pointS : WellFormed (pointAt (childEntry slot.stage s)))
    (pointT : WellFormed (pointAt (childEntry slot.stage t))) :
    let lhs := childCall a slot s stackS pcS liveS target returnS textS pointS
    let rhs := childCall b slot t stackT pcT liveT target returnT textT pointT
    ∃ u v events, Replay scope lhs.cpu events u ∧ Replay scope rhs.cpu events v ∧
      events.length ≤ instructionBound ∧ Completed slot s u lhs ∧ Completed slot t v rhs := by
  dsimp only
  let lhs := childCall a slot s stackS pcS liveS target returnS textS pointS
  let rhs := childCall b slot t stackT pcT liveT target returnT textT pointT
  obtain ⟨_, spS, _, inS, outS⟩ := dispatch_shape slot base s pcS liveS target
  obtain ⟨_, spT, _, inT, outT⟩ := dispatch_shape slot base t pcT liveT target
  have common : SamePublic lhs.toInvocation rhs.toInvocation := by
    refine ⟨spS.trans (pub ▸ spT.symm), ?_, ?_, returnS.trans returnT.symm⟩
    · change (childEntry slot.stage s).regs.get .rdi = (childEntry slot.stage t).regs.get .rdi
      rw [inS, inT, pub]
    · change (childEntry slot.stage s).regs.get .rsi = (childEntry slot.stage t).regs.get .rsi
      rw [outS, outT, pub]
  obtain ⟨u, v, events, runS, runT, count, endS, endT⟩ := serialPairedBounded common
  have replayS := Replay.ofEncode runS (childScoped a slot stackS pcS liveS target returnS textS pointS) textS.fetch
  have replayT := Replay.ofEncode runT (childScoped b slot stackT pcT liveT target returnT textT pointT) textT.fetch
  refine ⟨u, v, events, replayS, replayT, count,
    ⟨endS, endS.pc.trans returnS, endS.live, ?_, fun i => (endS.saved i).trans (setup_saved slot base s pcS liveS target i), ?_⟩,
    ⟨endT, endT.pc.trans returnT, endT.live, ?_, fun i => (endT.saved i).trans (setup_saved slot base t pcT liveT target i), ?_⟩⟩
  · rw [endS.stack, show lhs.toInvocation.cpu.regs.get .rsp = _ from spS, BitVec.sub_add_cancel]
  · intro p stable
    exact runS.keeps p (fun e present writes =>
      stable ((runS.accesses lhs.toInvocation.permissions e present).2.1 p writes))
  · rw [endT.stack, show rhs.toInvocation.cpu.regs.get .rsp = _ from spT, BitVec.sub_add_cancel]
  · intro p stable
    exact runT.keeps p (fun e present writes =>
      stable ((runT.accesses rhs.toInvocation.permissions e present).2.1 p writes))

#print axioms pairedChild

end Crypto.Ed25519.Sign.X86_64.Encode
