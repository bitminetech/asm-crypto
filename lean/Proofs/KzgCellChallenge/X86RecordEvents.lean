import Proofs.KzgCellChallenge.X86PublicLocal

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

namespace Crypto.Kzg.CellChallenge.X86_64

open X86
open Crypto.X86_64 (Event dataAccesses operandAccess)
open Crypto.HMACSHA256.X86_64 (localAccesses copyEvents)
open Crypto.Kzg.Challenge.X86_64 (move_q)

theorem commit_setup_public {s t : Cpu} (pc : s.rip = t.rip)
    (request : s.regs.get .rbp = t.regs.get .rbp) (index : s.regs.get .r15 = t.regs.get .r15)
    (table : tableAddress s 8#64 = tableAddress t 8#64) (sl : s.ms = none) (tl : t.ms = none) :
    eventsFor loadCommitment s = eventsFor loadCommitment t := by
  simp only [loadCommitment, eventsFor]
  simp (disch := first | exact sl | exact tl) only [load_effect, table_load]
  simp only [tableAddress, request] at table
  simp (config := {decide := true}) [countLoad, loadQ, tableLoad, observes, localAccesses, dataAccesses,
    operandAccess, Ea.addr, Ea.offset, Regs.get_set_same, Regs.get_set_ne, pc, request, index, table]

theorem index_events_public (cell : Bool) {s t : Cpu} (pc : s.rip = t.rip)
    (request : s.regs.get .rbp = t.regs.get .rbp) (index : s.regs.get .r15 = t.regs.get .r15)
    (table : tableAddress s (BitVec.ofNat 64 (indexSlot cell)) =
      tableAddress t (BitVec.ofNat 64 (indexSlot cell)))
    (dest : s.regs.get .rdi = t.regs.get .rdi) (sl : s.ms = none) (tl : t.ms = none) :
    eventsFor (writeIndex cell) s = eventsFor (writeIndex cell) t := by
  cases cell <;>
    simp only [tableAddress, indexSlot, request] at table
  all_goals simp only [writeIndex, Bool.false_eq_true, if_false, if_pos rfl, eventsFor]
  all_goals simp (disch := first | exact sl | exact tl) only [load_effect, table_load, bswap_step]
  all_goals simp (config := {decide := true}) [loadQ, tableLoad, storeQ, observes, localAccesses, dataAccesses,
    operandAccess, Ea.addr, Ea.offset, Regs.get_set_same, Regs.get_set_ne, pc, request, index, table, dest]
  all_goals exact table

theorem payload_setup_public (proof : Bool) {s t : Cpu} (pc : s.rip = t.rip)
    (request : s.regs.get .rbp = t.regs.get .rbp) (sl : s.ms = none) (tl : t.ms = none) :
    eventsFor (if proof then prepareProof else preparePayload) s =
      eventsFor (if proof then prepareProof else preparePayload) t := by
  cases proof
  · simp only [Bool.false_eq_true, if_false, preparePayload, eventsFor]
    simp (disch := first | exact sl | exact tl) only [add_imm_q, move_q]
    simp (disch := first | exact sl | exact tl | decide | rfl) only [
      step_shift_reg_nonzero, Crypto.Poly1305.X86_64.step_add_operand]
    simp (config := {decide := true}) [countLoad, observes, localAccesses, dataAccesses, operandAccess,
      Ea.addr, Ea.offset, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get_set_ne, pc, request]
  · change eventsFor prepareProof s = eventsFor prepareProof t
    simp only [prepareProof, eventsFor]
    simp (disch := first | exact sl | exact tl | decide | rfl) only [
      step_imulr, Crypto.Poly1305.X86_64.step_add_operand]
    simp (config := {decide := true}) [countLoad, observes, localAccesses, dataAccesses, operandAccess,
      Ea.addr, Ea.offset, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get_set_ne, pc, request]

theorem commitment_pointer_public {image : Image} {base : Val} {a b : Invocation image base}
    (same : SamePublic a b) {i : Nat} (ai : i < a.args.commitments.size) (bi : i < b.args.commitments.size) :
    (commitmentSource (c := a) ⟨i, ai⟩).base = (commitmentSource (c := b) ⟨i, bi⟩).base := by
  change a.request.pointers[i] = b.request.pointers[i]
  have pa : i < a.request.pointers.toList.length := by simpa using ai
  have pb : i < b.request.pointers.toList.length := by simpa using bi
  have h : a.request.pointers.toList[i]'pa = b.request.pointers.toList[i]'pb := by
    have eq := congrArg (fun l : List Val => l[i]?) same.pointers
    have ah := getElem?_pos a.request.pointers.toList i pa
    have bh := getElem?_pos b.request.pointers.toList i pb
    change a.request.pointers.toList[i]? = b.request.pointers.toList[i]? at eq
    rw [ah, bh] at eq
    exact Option.some.inj eq
  simpa using h

theorem commitment_events_public {image : Image} {base : Val} {a b : Invocation image base}
    (same : SamePublic a b) {i : Nat} {s t : Cpu} (left : CommitmentLoop a i s)
    (right : CommitmentLoop b i t) (la : CommitmentEventState a i s) (lb : CommitmentEventState b i t) :
    commitmentEvents s = commitmentEvents t := by
  let x := commitGuard s
  let y := commitGuard t
  have sa := commitment_guard_effect left (Nat.le_of_lt la.inside)
  have sb := commitment_guard_effect right (Nat.le_of_lt lb.inside)
  have ra : x.regs.get .rbp = a.request.base := (congrArg (fun b => b.get .rbp) sa.2.1).trans left.request
  have rb : y.regs.get .rbp = b.request.base := (congrArg (fun b => b.get .rbp) sb.2.1).trans right.request
  have ix : x.regs.get .r15 = y.regs.get .r15 :=
    (congrArg (fun b => b.get .r15) sa.2.1).trans (left.index.trans (right.index.symm.trans
      (congrArg (fun b => b.get .r15) sb.2.1).symm))
  have head := guard_events_public .commitments (left.pc.trans right.pc.symm) left.live right.live
  have args := commit_setup_public (la.guardPC.trans lb.guardPC.symm) (ra.trans (same.request.trans rb.symm)) ix
    (la.table.trans (same.table.trans lb.table.symm)) la.guardLive lb.guardLive
  have tail := latch_events_public .commitments (la.tailPC.trans lb.tailPC.symm) la.tailLive lb.tailLive
  have source := la.source.trans ((commitment_pointer_public same la.inside lb.inside).trans lb.source.symm)
  have dst : (commitSetup x).regs.get .rdi = (commitSetup y).regs.get .rdi := by
    rw [show (commitSetup x).regs.get .rdi = _ from la.dest, show (commitSetup y).regs.get .rdi = _ from lb.dest,
      commitmentDest, commitmentDest, same.work]
  unfold commitmentEvents
  change _ ++ copyEvents (commitSetup x).rip (commitSetup x |>.regs.get .rsi) (commitSetup x |>.regs.get .rdi) _ ++ _ =
    _ ++ copyEvents (commitSetup y).rip (commitSetup y |>.regs.get .rsi) (commitSetup y |>.regs.get .rdi) _ ++ _
  rw [head, args, tail]
  have next : (commitSetup x).rip = (commitSetup y).rip := la.setupPC.trans lb.setupPC.symm
  rw [next, source, dst]

end Crypto.Kzg.CellChallenge.X86_64
