import Proofs.Ed25519Verify.X86SuccessTail

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event MemoryEffect)
open Crypto.Keccak256 (byteLength)
open Crypto.SHA512Block.X86_64 (blockObservation)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Native (Replay)

def compareFlagged (s : Cpu) : Cpu := execute flagCode (execute compareCode s)

theorem flag_stack (s : Cpu) (live : s.ms = none) :
    (execute flagCode s).regs.get .rsp = s.regs.get .rsp := by
  simp only [flagCode, execute, List.foldl_cons, List.foldl_nil]
  rw [step_setcc_reg _ _ (show Live s from live)]
  rw [step_movx _ _ _ _ _ (by exact live)]
  simp only [Regs.get_set_ne _ .rax .rsp _ (by decide)]

theorem EntryInput.compareRead {profile base scope root s seen} (a : EntryInput profile base scope root)
    (cursor : Cursor base root scope seen s 440) : CompareRead a.localAuthority s := by
  refine ⟨?_, ?_⟩
  · intro j fit
    rw [cursor.regs.stack]
    have inside := a.frameOffset 1176 616 j (by decide) (by omega)
    have own := a.frameInput.own _ inside
    exact ⟨a.frameInput.canonical _ (.inr own), .inr own, a.frameInput.read _ inside⟩
  · intro j fit
    rw [cursor.regs.signature]
    have inside := caller_region_contains_offset (signatureRegion root) a.signatureValid j
      (by change j < 64; omega)
    have own := a.signatureOwned _ inside
    exact ⟨a.frameInput.canonical _ (.inl own), .inl own, a.signatureRead _ inside⟩

def flagTail (s : Cpu) : Cpu := report (compareFlagged s)

theorem EntryInput.goodFlag {profile base scope root s seen} (a : EntryInput profile base scope root)
    (cursor : Cursor base root scope seen s 440)
    (expectedFlag : (expected a) =
      ⟨0, some (decide (fieldAt s (s.regs.get .rsp) = signatureR root))⟩) :
    ∃ events, Replay scope s events (returned (flagTail s)) ∧
      events = blockObservation compareCode s ++
        [(base + 487#64, setEqual, []), (base + 490#64, expandFlag, [])] ++
        reportTrace base (root.regs.get .rcx) ++ blockObservation restore (flagTail s) ∧
      SerialResult root (returned (flagTail s)) (expected a) ∧
      (flagTail s).rip = base + 517#64 ∧
      (flagTail s).regs.get .rsp = root.regs.get .rsp - 664#64 ∧ (flagTail s).ms = none := by
  let c := execute compareCode s
  let f := compareFlagged s
  have cmp := comparison_replay cursor.pc cursor.live (a.rootBytes cursor.replay) a.textAuthority
    a.localScoped (a.compareRead cursor) a.ownsText
  have hc := compared s cursor.live
  have pc : c.rip = base + 487#64 := by
    rw [show c.rip = _ from hc.pc, cursor.pc, BitVec.add_assoc]
    rfl
  have fla := flag_replay hc.live pc (a.rootBytes (cursor.replay.append cmp)) a.ownsText a.keepsText
  obtain ⟨value, dest, unchanged, fLive, fPC⟩ := set_flag c hc.live
  have fFlag : f.regs.get .r13 = root.regs.get .rcx :=
    dest.trans (hc.valid.trans cursor.regs.flag)
  have fStart : f.rip = base + 493#64 := by
    rw [show f.rip = _ from fPC, pc, BitVec.add_assoc]
    rfl
  have fSP : f.regs.get .rsp = root.regs.get .rsp - 664#64 :=
    (flag_stack c hc.live).trans (hc.stack.trans cursor.regs.stack)
  have canonical : canonical (f.rip + 24#64) = true := by
    rw [fStart, BitVec.add_assoc]
    exact a.frameInput.canonical _ (a.ownsText 517 (by decide +kernel))
  have pre := (cursor.replay.append cmp).append fla
  have wrote := report_replay fStart fLive (a.rootBytes pre) a.textAuthority a.localScoped a.ownsText canonical (by
    intro j fit
    rw [fFlag]
    have p := caller_region_contains_offset (flagRegion root) a.flagValid j fit
    exact ⟨a.frameInput.canonical _ (.inr (a.flagOwned _ p)), a.flagOwned _ p, a.flagWrite _ p⟩)
  rw [fFlag] at wrote
  have final := report_effect f fLive canonical
  have finalSP : (flagTail s).regs.get .rsp = root.regs.get .rsp - 664#64 := by
    rw [show flagTail s = report f from rfl, final]
    exact (Regs.get_set_ne _ .rax .rsp _ (by decide)).trans fSP
  have finalPC : (flagTail s).rip = base + 517#64 := by
    rw [show flagTail s = report f from rfl, final]
    change f.rip + 24#64 = _
    rw [fStart, BitVec.add_assoc]
    rfl
  have finalLive : (flagTail s).ms = none := by rw [show flagTail s = report f from rfl, final]; exact fLive
  have finalStatus : (flagTail s).regs.get .rax = 0 := by
    rw [show flagTail s = report f from rfl, final]
    exact Regs.get_set_same f.regs .rax 0
  have finalMem : (flagTail s).mem = f.mem.writeSize .q (root.regs.get .rcx) (f.regs.get .rax) := by
    rw [show flagTail s = report f from rfl, final, fFlag]
  have middleMem : f.mem = s.mem := unchanged.trans hc.memory
  have saved : KeepsSaved root (flagTail s) := by
    apply cursor.saved.ofFrame
    intro j fit
    rw [finalMem, middleMem]
    let w : MemoryEffect := .write .q (root.regs.get .rcx) (f.regs.get .rax)
    change (w.apply s.mem).read _ = _
    apply w.frame
    rintro ⟨i, bound, eq⟩
    apply a.flagApart (savedBase root + BitVec.ofNat 64 j)
    refine ⟨?_, a.frameOffset 1792 48 j (by decide) fit⟩
    rw [eq]
    exact caller_region_contains_offset _ a.flagValid i bound
  obtain ⟨back, returnRun, _, tail, result, sameMem⟩ :=
    a.runReturnStack finalSP (pre.append wrote) finalStatus finalPC finalLive saved
  refine ⟨_, ((cmp.append fla).append wrote).append returnRun, by rw [tail], ?_, finalPC, finalSP, finalLive⟩
  rw [expectedFlag]
  refine ⟨result, ?_, a.serialFrame ((pre.append wrote).append returnRun)⟩
  rw [sameMem, finalMem, readSize_writeSize_q, show f.regs.get .rax = _ from value]
  have test : c.flags.zf = decide (fieldAt s (s.regs.get .rsp) = signatureR root) := by
    rw [hc.zf, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    change totalDifference s = 0#64 ↔ _
    rw [difference_zero, a.sigLow cursor.replay cursor.regs]
  rw [test]
  rfl

#print axioms EntryInput.goodFlag

end Crypto.Ed25519.Verify.X86_64
