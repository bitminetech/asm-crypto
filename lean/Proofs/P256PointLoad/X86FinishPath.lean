import Proofs.P256PointLoad.X86Finish
import Proofs.P256PointLoad.X86Native

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataPermitted dataEvents dataEvents_append data_grants_of_events localAccesses)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority LinkedReplay)

set_option maxRecDepth 17000
set_option maxHeartbeats 8000000

theorem scan_checked : checkPath 434 (compareOutput ++ [compareResult]) = true := by decide +kernel
theorem success_checked : checkPath 489 [successStatus] = true := by decide +kernel

def finishReads (p : Val) : List DataAccess :=
  [96, 104, 112, 120, 0, 8, 16, 24].map (fun off => ⟨false, p + off, 8⟩)

private theorem load_access (s : Cpu) (r : GPR) (off : Val) :
    localAccesses s (scanWord r off) = some [⟨false, s.regs.get .rsp + off, 8⟩] := by
  simp [scanWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset]

private theorem xor_access (s : Cpu) (r : GPR) (off : Val) (len : Nat) :
    localAccesses s (xorCoordinate r off len) = some [⟨false, s.regs.get .rsp + off, 8⟩] := by
  simp [xorCoordinate, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset]

theorem finish_observations (s : Cpu) (live : s.ms = none) :
    dataEvents (compareOutput ++ [compareResult]) s = some (finishReads (s.regs.get .rsp)) := by
  have pure (t : Cpu) (d r : GPR) : localAccesses t (join d r) = some [] := rfl
  have statusAccess (t : Cpu) : localAccesses t errorStatus = some [] := rfl
  have branchAccess (t : Cpu) : localAccesses t compareResult = some [] := rfl
  simp (config := {decide := true}) [compareOutput, finishReads, dataEvents, load_access, xor_access, pure, statusAccess, branchAccess,
    load_step, xor_step, join_step, loadState, xorState, joinState, assign, assignLogic, Regs.get_set_ne, live]

theorem scanned_branch (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 7#64) = true) :
    step compareResult s = s.setRip (s.rip + if s.flags.zf then 2#64 else 7#64) := by
  unfold compareResult
  rw [step_jcc _ _ live (fun _ => by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using target)]
  cases flags : s.flags.zf <;> simp [Cc.eval, flags, Cpu.setRip, BitVec.add_assoc, BitVec.reduceAdd]

def finishTrace (s : Cpu) : List Crypto.X86_64.Event :=
  let scanned := execute compareOutput s
  parentTrace (compareOutput ++ [compareResult]) s ++
    (if scanned.flags.zf then parentTrace [successStatus] (step compareResult scanned) else [])

theorem finish_observed {base : Val} {a : Authority} {s : Cpu} (pc : s.rip = base + 434#64)
    (live : s.ms = none) (image : loaded frameImage base s) (fetch : CodeAuthority frameImage base a)
    (target : canonical (base + 494#64) = true)
    (data : ∀ event ∈ finishReads (s.regs.get .rsp), DataPermitted a event) :
    LinkedReplay (family base) a s (finishTrace s) (selectOutcome (execute compareOutput s)) := by
  let scanned := execute compareOutput s
  let next := step compareResult scanned
  have afterScan := scan_effect s live
  have branchTarget : canonical (scanned.rip + 7#64) = true := by
    rw [show scanned.rip = _ from afterScan.pc, pc]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using target
  have afterBranch := scanned_branch scanned afterScan.running branchTarget
  have running : next.ms = none := by
    change (step compareResult scanned).ms = none
    rw [afterBranch]
    exact afterScan.running
  have core : execute (compareOutput ++ [compareResult]) s = next := by
    rw [Crypto.Poly1305.X86_64.execute_append]
    rfl
  have entry : Crypto.Poly1305.X86_64.CodeAuthority frameImage base a := ⟨fetch.code, fetch.separate⟩
  have friendly := data_grants_of_events (finish_observations s live) data
  obtain ⟨events, checked⟩ := path_replay scan_checked pc image entry friendly (core.symm ▸ running)
  rw [core] at checked
  have front : LinkedReplay (family base) a s (parentTrace (compareOutput ++ [compareResult]) s) next := by
    rw [← parent_trace checked]
    exact parent_linked checked
  unfold finishTrace
  change LinkedReplay (family base) a s
    (parentTrace (compareOutput ++ [compareResult]) s ++ (if scanned.flags.zf then parentTrace [successStatus] next else []))
    (if scanned.flags.zf then step successStatus next else next)
  cases accepted : scanned.flags.zf
  · simpa only [List.append_nil] using front
  · have site : next.rip = base + 489#64 := by
      change (step compareResult scanned).rip = _
      rw [afterBranch, if_pos accepted, show scanned.rip = _ from afterScan.pc, pc]
      simp only [Cpu.setRip, BitVec.add_assoc, BitVec.reduceAdd]
    have valid := front.keeps_code fetch image
    have ready := (outcome_effect scanned afterScan.running branchTarget).running
    have finishLive : (step successStatus next).ms = none := by
      change (if scanned.flags.zf then step successStatus next else next).ms = none at ready
      rwa [if_pos accepted] at ready
    obtain ⟨back, last⟩ := path_replay success_checked site valid entry
      (data_grants_of_events (show dataEvents [successStatus] next = some [] from rfl) (by simp)) finishLive
    rw [← parent_trace last]
    exact front.append (parent_linked last)

theorem finish_replay {base : Val} {a : Authority} {s : Cpu} (pc : s.rip = base + 434#64)
    (live : s.ms = none) (image : loaded frameImage base s) (fetch : CodeAuthority frameImage base a)
    (target : canonical (base + 494#64) = true)
    (data : ∀ event ∈ finishReads (s.regs.get .rsp), DataPermitted a event) :
    ∃ events, LinkedReplay (family base) a s events (selectOutcome (execute compareOutput s)) :=
  ⟨_, finish_observed pc live image fetch target data⟩

end Crypto.P256.PointLoad.X86_64
