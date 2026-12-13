import Proofs.Ed25519Verify.RISCV64PathUniqueness
import Proofs.Ed25519PointAdd.RISCV64Paired

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.RISCV64.SailPort hiding scalar
open Crypto.Poly1305.RISCV64 (PublicFlow scalar)
open Crypto.Ed25519.PointAdd.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode scalarReturn_observedPublic BorrowedSailTrace)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Contained Environment Run)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.Poly1305.RISCV64 (align_link)
open Crypto.SHA512Block.RISCV64 (wideLeave wideLeave_effect)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem exitPC {base : Addr} {c : Invocation base} {s : CPU} (tail : ReturnTail c s) :
    (Crypto.Ed25519.PointAdd.RISCV64.returned s).pc = c.cpu.reg 1#5 := by
  have slots : s.reg 2#5 + 576#64 = Crypto.Ed25519.PointAdd.RISCV64.savedBase c.cpu := by rw [tail.stack]; unfold Crypto.Ed25519.PointAdd.RISCV64.savedBase; bv_omega
  have link : s.mem.read64 (Crypto.Ed25519.PointAdd.RISCV64.savedBase c.cpu) = c.cpu.reg 1#5 := by
    simpa (config := {decide := true}) [frameSlot] using tail.saved ⟨0, by decide⟩
  change (Crypto.Poly1305.RISCV64.execute (wideLeave 576) s).pc = _
  rw [(wideLeave_effect s 576).2.1, slots, link]
  exact align_link _ c.returnEven

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem add_pair {base : Addr} {c d : Call base} {left right : BorrowScope}
    (same : SamePublic c d)
    (outsideL : ¬(borrow base c.toInvocation.cpu).protected (c.cpu.reg 1#5))
    (outsideR : ¬(borrow base d.toInvocation.cpu).protected (d.cpu.reg 1#5))
    (holdsL : Contained (borrow base c.cpu) left) (holdsR : Contained (borrow base d.cpu) right)
    (envL : Environment left) (envR : Environment right) (tickL tickR : Nat)
    (m n : Machine) (boardL : ScalarBoard m) (boardR : ScalarBoard n)
    (stateL : StateAgrees m c.cpu) (stateR : StateAgrees n d.cpu) :
    ∃ outL outR nextL nextR ev,
      Progress left envL tickL m c.cpu ev nextL outL ∧ Progress right envR tickR n d.cpu ev nextR outR ∧
      ReferenceResult c outL ∧ ReferenceResult d outR ∧ ev.length ≤ 2798 ∧
      (∀ p, left.protected p → ¬(borrow base c.cpu).exclusive p → outL.mem.cells p = c.cpu.mem.cells p) ∧
      (∀ p, right.protected p → ¬(borrow base d.cpu).exclusive p → outR.mem.cells p = d.cpu.mem.cells p) := by
  obtain ⟨s, t, events, a, b, l, r⟩ := pairedPrefix same 18 (by decide)
  have exitA : ReturnTail c.toInvocation s := ⟨a.pc, a.text, a.stack, a.saved⟩
  have exitB : ReturnTail d.toInvocation t := ⟨b.pc, b.text, b.stack, b.saved⟩
  obtain ⟨e, tailL, _, ea⟩ := exitA.counted a.returnArea (c.toInvocation.permissions.preserved a.perms)
  obtain ⟨f, tailR, _, eb⟩ := exitB.counted b.returnArea (d.toInvocation.permissions.preserved b.perms)
  have flow : PublicFlow [0,2] s t := by
    refine ⟨a.pc.trans b.pc.symm, ?_⟩
    intro u h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact a.stack.trans ((congrArg (fun sp => sp - 688#64) same.stack).trans b.stack.symm)
  have sameTail : observePolyCode returnCode s = observePolyCode returnCode t := by
    rw [show returnCode = returnCode.dropLast ++ [scalar .ret 2] by decide +kernel]
    exact scalarReturn_observedPublic flow (by decide +kernel)
  have equal := ea.trans (sameTail.trans eb.symm)
  have runL := l.append tailL
  have runR := r.append (equal.symm ▸ tailR)
  obtain ⟨u, evtL, refL, count, valueL⟩ := serial_addition c.toInvocation
  obtain ⟨v, evtR, refR, _, valueR⟩ := serial_addition d.toInvocation
  have knowL := uniqueClosedPath runL refL (fun h => outsideL (exitPC exitA ▸ h))
    (fun h => outsideL (valueL.link ▸ h)) m boardL.decode
  have knowR := uniqueClosedPath runR refR (fun h => outsideR (exitPC exitB ▸ h))
    (fun h => outsideR (valueR.link ▸ h)) n boardR.decode
  rw [← knowL.2] at valueL
  rw [← knowR.2] at valueR
  let p := holdsL.environment envL tickL
  let q := holdsR.environment envR tickR
  let cellL : c.Environment := ⟨p.schedule, p.event, p.permitted, m, boardL, stateL⟩
  let cellR : d.Environment := ⟨q.schedule, q.event, q.permitted, n, boardR, stateR⟩
  obtain ⟨outL, ⟨nextL, ranL, agreeL, sysL⟩, resultL, ownL⟩ := scheduledResult c cellL runL valueL
  obtain ⟨outR, ⟨nextR, ranR, agreeR, sysR⟩, resultR, ownR⟩ := scheduledResult d cellR runR valueR
  have originalL : Run envL tickL m c.cpu (events ++ e) nextL outL := by
    have h : Run p 0 m c.cpu (events ++ e) nextL outL := ranL
    simpa only [Nat.add_zero] using holdsL.embed envL tickL h
  have originalR : Run envR tickR n d.cpu (events ++ e) nextR outR := by
    have h : Run q 0 n d.cpu (events ++ e) nextR outR := ranR
    simpa only [Nat.add_zero] using holdsR.embed envR tickR h
  refine ⟨outL, outR, nextL, nextR, events ++ e,
    ⟨originalL, agreeL, sysL, fun e h a ha => holdsL.access (ownL e h a ha)⟩,
    ⟨originalR, agreeR, sysR, fun e h a ha => holdsR.access (ownR e h a ha)⟩,
    resultL, resultR, knowL.1.symm ▸ count, ?_, ?_⟩
  · intro p held separate
    exact originalL.keepsCell held (fun e h a ha hit => separate ((ownL e h a ha).2.1 p hit))
  · intro p held separate
    exact originalR.keepsCell held (fun e h a ha hit => separate ((ownR e h a ha).2.1 p hit))

end Crypto.Ed25519.Verify.RISCV64
