import Proofs.Ed25519Verify.ARM64RootEntry

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (Operation PureOperation LinkedExecution LinkedSchedule)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt checkStraightLine)
open Crypto.Ed25519.Sign.ARM64 (Schedule)

private def branchKey : Instr := .cbz .W64 false .x0 12
private def statusReject : Instr := .moveWide .W64 .MOVZ .x0 5 0
private def jumpReturn : Instr := .b 316

theorem operation_cbz (r : Reg) (delta : BitVec 64) :
    PureOperation (.cbz .W64 false r delta) := by
  constructor
  · intro s; rfl
  · intro s
    change (if s.readReg64 r == 0 then s.setPC (s.pc + delta) else s.advancePC).mem = s.mem
    split <;> rfl
  · intro s
    change CPUProjection (if s.readReg64 r == 0 then s.setPC (s.pc + delta) else s.advancePC) =
      if (CPUProjection s).readReg64 r == 0 then (CPUProjection s).setPC ((CPUProjection s).pc + delta)
      else (CPUProjection s).advancePC
    rw [projection_read64, projection_pc]
    split <;> cases s <;> rfl
  · intro s
    change GlobalTail (if s.readReg64 r == 0 then s.setPC (s.pc + delta) else s.advancePC) = GlobalTail s
    split <;> rfl

theorem operation_bCond (cond : CondCode) (delta : BitVec 64) :
    PureOperation (.bCond cond delta) := by
  constructor
  · intro s; rfl
  · intro s; change (if ConditionHolds cond s.pstate then s.setPC (s.pc + delta) else s.advancePC).mem = s.mem
    split <;> rfl
  · intro s
    change CPUProjection (if ConditionHolds cond s.pstate then s.setPC (s.pc + delta) else s.advancePC) =
      if ConditionHolds cond (CPUProjection s).pstate then (CPUProjection s).setPC ((CPUProjection s).pc + delta)
        else (CPUProjection s).advancePC
    have pstate : (CPUProjection s).pstate = s.pstate := rfl
    rw [pstate, projection_pc]
    split <;> cases s <;> rfl
  · intro s
    change GlobalTail (if ConditionHolds cond s.pstate then s.setPC (s.pc + delta) else s.advancePC) = GlobalTail s
    split <;> rfl

theorem operation_jump (delta : BitVec 64) : PureOperation (.b delta) := by
  constructor <;> intro s <;> cases s <;> rfl

theorem oneStep {base : BitVec 64} {s : State} {off : Nat} {op : Instr}
    (inText : off + 4 ≤ entryExtent) (checked : decodeAt program off = some op)
    (pc : s.pc = base + BitVec.ofNat 64 off) (live : s.status = .Running)
    (after : (execute op s).status = .Running)
    (code : (program base).CodeLoaded s.mem) (legal : Operation op) :
    LinkedExecution (rootImage base) s [instructionObservation op s] (execute op s) := by
  have n : off < 2^64 := by unfold entryExtent at inText; omega
  have siteOffset : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt n]
  have site : (program base).fetch s.pc = some op := by
    change ((program base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rw [siteOffset]
    exact checked
  exact .step (routine := ()) legal live site (loaded_fetch_of_fetch code site) (.nil _ after)

def keyGate (s : State) : State :=
  if s.readReg64 .x0 = 0 then execute branchKey s else
    runDecoded [branchKey, statusReject, jumpReturn] s

theorem keyGate_effect (s : State) :
    (keyGate s).pc = s.pc + (if s.readReg64 .x0 = 0 then 12 else 324) ∧
      (keyGate s).sp = s.sp ∧ (keyGate s).mem = s.mem ∧
      (keyGate s).status = s.status ∧
      (keyGate s).readReg64 .x0 = (if s.readReg64 .x0 = 0 then 0 else 5) := by
  have selected : execute branchKey s =
      if s.readReg64 .x0 == 0 then s.setPC (s.pc + 12#64) else s.advancePC := rfl
  by_cases zero : s.readReg64 .x0 = 0
  · have test : (s.readReg64 .x0 == 0) = true := beq_iff_eq.mpr zero
    unfold keyGate
    simp only [if_pos zero, selected, test, if_true]
    exact ⟨rfl, rfl, rfl, rfl, zero⟩
  · have test : (s.readReg64 .x0 == 0) = false := by
      cases h : (s.readReg64 .x0 == 0) with
      | false => rfl
      | true => exact False.elim (zero (beq_iff_eq.mp h))
    unfold keyGate
    simp only [if_neg zero]
    have computes : runDecoded [branchKey, statusReject, jumpReturn] s =
      execute jumpReturn (execute statusReject (execute branchKey s)) := rfl
    simp only [computes, selected, test, Bool.false_eq_true, if_false]
    simp (config := {decide := true}) [statusReject, jumpReturn, execute, execInstWithSvc, execMoveWide,
      State.writeReg64, State.writeReg, State.readReg64, State.readReg, RegFile.write, RegFile.read,
      State.setPC, State.advancePC, BitVec.add_assoc]

set_option maxRecDepth 10000 in
theorem keyGate_replay {base : BitVec 64} {s : State}
    (pc : s.pc = base + 60#64) (live : s.status = .Running)
    (code : (program base).CodeLoaded s.mem) :
    ∃ events, LinkedExecution (rootImage base) s events (keyGate s) ∧
      events.length = (if s.readReg64 .x0 = 0 then 1 else 3) := by
  let t := execute branchKey s
  have mem : t.mem = s.mem := (operation_cbz .x0 12).keepsMemory s
  have running : t.status = .Running := by
    change (if s.readReg64 .x0 == 0 then s.setPC (s.pc + 12#64) else s.advancePC).status = _
    split <;> exact live
  have first := oneStep (off := 60) (op := branchKey) (by decide) (by decide +kernel) pc live running code
    (.pure (operation_cbz .x0 12))
  by_cases ok : s.readReg64 .x0 = 0
  · exact ⟨_, by simpa only [keyGate, if_pos ok] using first, by simp only [if_pos ok, List.length_singleton]⟩
  · have tPC : t.pc = base + 64#64 := by
      change (if s.readReg64 .x0 == 0 then s.setPC (s.pc + 12#64) else s.advancePC).pc = _
      rw [if_neg (by simpa only [beq_iff_eq] using ok)]
      change s.pc + 4#64 = _
      rw [pc, BitVec.add_assoc]
      rfl
    let u := execute statusReject t
    have uLive : u.status = .Running := running
    have second := oneStep (off := 64) (op := statusReject) (by decide) (by decide +kernel)
      tPC running uLive (mem.symm ▸ code) (.localStep rfl)
    have uPC : u.pc = base + 68#64 := by change t.pc + 4#64 = _; rw [tPC, BitVec.add_assoc]; rfl
    have third := oneStep (off := 68) (op := jumpReturn) (by decide) (by decide +kernel)
      uPC uLive uLive (second.keeps_code (mem.symm ▸ code)) (.pure (operation_jump 316))
    have path := (first.append second).append third
    refine ⟨[instructionObservation branchKey s, instructionObservation statusReject t, instructionObservation jumpReturn u], ?_, ?_⟩
    · simpa only [keyGate, if_neg ok] using path
    · simp only [if_neg ok]
      rfl

end Crypto.Ed25519.Verify.ARM64
