import Proofs.SHA512Update.RISCV64Result
import Proofs.SHA512Blocks.RISCV64OrdinaryGateTrace

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512Blocks.RISCV64.Caller (updateDescriptorCode updateDescriptorChecked updateDescriptorBound
  skipBlocksCode skipBlocksChecked skipBlocksBound gateEffect)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count borrowedSegment_observed
  observePolyCode observePolyCode_length observeAppend observePoly_eq)

structure PublicEntry (s t : CPU) : Prop where
  stack : s.reg 2#5 = t.reg 2#5
  context : s.reg 10#5 = t.reg 10#5
  descriptor : s.reg 11#5 = t.reg 11#5
  source : seedUpdateInput s = seedUpdateInput t
  length : messageCount s = messageCount t
  filled : fill s = fill t
  link : s.reg 1#5 = t.reg 1#5

private def updateEntryPublic : List Reg := [0, 2, 10, 11]
private def savedPublic := (publicPath (callerEnter 0) updateEntryPublic).getD []
private def gatePublic : List Reg := [0, 18]

private theorem descriptorObserved {s t : CPU} (same : PublicFlow updateEntryPublic s t) :
    observePolyCode updateDescriptorCode s = observePolyCode updateDescriptorCode t := by
  let code := seedUpdateInitial.take 8
  let branch := Crypto.SHA512Block.RISCV64.scalar (.branch .eq 19 0 82#64) 4
  have defined : (publicPath code updateEntryPublic).isSome = true := by decide +kernel
  obtain ⟨_, flow⟩ := Option.isSome_iff_exists.mp defined
  obtain ⟨events, after⟩ := public_path flow same
  have front := (observePoly_eq code s).trans (events.trans (observePoly_eq code t).symm)
  have last (u : CPU) : observePolyCode [branch] u = [[Access.fetch u.pc 4]] := rfl
  change observePolyCode (code ++ [branch]) s = observePolyCode (code ++ [branch]) t
  rw [observeAppend, observeAppend, front, last, last, after.pc]

private theorem gateObserved {s t : CPU} (same : PublicFlow gatePublic s t) :
    observePolyCode skipBlocksCode s = observePolyCode skipBlocksCode t := by
  let code := seedUpdateCheckBlocks.take 1
  let branch := Crypto.SHA512Block.RISCV64.scalar (.branch .eq 12 0 20#64) 2
  have defined : (publicPath code gatePublic).isSome = true := by decide +kernel
  obtain ⟨_, flow⟩ := Option.isSome_iff_exists.mp defined
  obtain ⟨events, after⟩ := public_path flow same
  have front := (observePoly_eq code s).trans (events.trans (observePoly_eq code t).symm)
  have last (u : CPU) : observePolyCode [branch] u = [[Access.fetch u.pc 2]] := rfl
  change observePolyCode (code ++ [branch]) s = observePolyCode (code ++ [branch]) t
  rw [observeAppend, observeAppend, front, last, last, after.pc]

theorem prefix_matched {base s t m n ex ey}
    (left : CallerMemory base s m ex) (right : CallerMemory base t n ey) (pub : PublicEntry s t) :
    ∃ events, BorrowedSailTrace (updateScope base s ex).protected s events (described s) ∧
      BorrowedSailTrace (updateScope base t ey).protected t events (described t) ∧ events.length ≤ 32 := by
  have entry : PublicFlow updateEntryPublic s t := by
    refine ⟨left.pc.trans right.pc.symm, ?_⟩
    intro r hit
    simp only [updateEntryPublic, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact pub.stack
    · exact pub.context
    · exact pub.descriptor
  have saveFlow : publicPath (callerEnter 0) updateEntryPublic = some savedPublic := by decide +kernel
  obtain ⟨_, saveS, saveT, saved, saveCost⟩ := borrowedSegment_matchedPublic_count left.save_admission right.save_admission
    left.permissions right.permissions save_checked.1 save_checked.2 seedUpdateSave_decode saveFlow entry
  have flow : PublicFlow updateEntryPublic (opened s) (opened t) :=
    ⟨saved.pc, fun r h => saved.regs r ((by decide +kernel : ∀ r : Reg, r ∈ updateEntryPublic → r ∈ savedPublic) r h)⟩
  have ds := borrowedSegment_observed left.descriptor_admission updateDescriptorChecked.1 updateDescriptorChecked.2
    updateDescriptorBound (left.permissions.preserved saveS.permissions)
  have dt := borrowedSegment_observed right.descriptor_admission updateDescriptorChecked.1 updateDescriptorChecked.2
    updateDescriptorBound (right.permissions.preserved saveT.permissions)
  have eq := descriptorObserved flow
  refine ⟨_, saveS.append ds, saveT.append (eq.symm ▸ dt), ?_⟩
  simp only [List.length_append, saveCost, observePolyCode_length]
  decide +kernel

theorem skip_blocks_matched {scopeS scopeT : Crypto.Baseline.BorrowScope} {s t : CPU}
    (ls : SegmentAccess Crypto.SHA512Blocks.RISCV64.Caller.skipBlocksImage skipBlocksCode s (execute skipBlocksCode s))
    (lt : SegmentAccess Crypto.SHA512Blocks.RISCV64.Caller.skipBlocksImage skipBlocksCode t (execute skipBlocksCode t))
    (rs : Crypto.HMACSHA256.RISCV64.ScopedPermissions scopeS s.mem)
    (rt : Crypto.HMACSHA256.RISCV64.ScopedPermissions scopeT t.mem)
    (pc : s.pc = t.pc) (len : s.reg 18#5 = t.reg 18#5) :
    ∃ events, BorrowedSailTrace scopeS.protected s events (execute skipBlocksCode s) ∧ BorrowedSailTrace scopeT.protected t events (execute skipBlocksCode t) ∧
      events.length = skipBlocksCode.length := by
  have same : PublicFlow gatePublic s t := by
    refine ⟨pc, ?_⟩
    intro r member
    simp only [gatePublic, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact len
  have ss := borrowedSegment_observed ls skipBlocksChecked.1 skipBlocksChecked.2 skipBlocksBound rs
  have ts := borrowedSegment_observed lt skipBlocksChecked.1 skipBlocksChecked.2 skipBlocksBound rt
  exact ⟨_, ss, (gateObserved same).symm ▸ ts, observePolyCode_length _ _⟩

theorem fresh_prefix_matched {base s t m n ex ey}
    (left : CallerMemory base s m ex) (right : CallerMemory base t n ey) (pub : PublicEntry s t)
    (freshS : fill s = 0#64) (freshT : fill t = 0#64) :
    ∃ events, BorrowedSailTrace (updateScope base s ex).protected s events (afterGate s) ∧
      BorrowedSailTrace (updateScope base t ey).protected t events (afterGate t) ∧ events.length ≤ 36 := by
  obtain ⟨_, ds, dt, cost⟩ := prefix_matched left right pub
  have x := (described_replays (scope := updateScope base s ex) left.opening).2
  have y := (described_replays (scope := updateScope base t ey) right.opening).2
  have pc : (described s).pc = (described t).pc := by
    rw [x.cursor, y.cursor, if_pos freshS, if_pos freshT]
  obtain ⟨_, gs, gt, gateCost⟩ := skip_blocks_matched (left.fresh_gate_admission freshS) (right.fresh_gate_admission freshT)
    (left.permissions.preserved ds.permissions) (right.permissions.preserved dt.permissions)
    pc (x.remaining.trans (pub.length.trans y.remaining.symm))
  refine ⟨_, ds.append gs, dt.append gt, ?_⟩
  have small : skipBlocksCode.length ≤ 4 := by decide +kernel
  simp only [List.length_append, gateCost]
  omega

end Crypto.SHA512Update.RISCV64
