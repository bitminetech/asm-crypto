import Proofs.KzgFft.ARMIndexTrace

set_option autoImplicit false
namespace Crypto.Kzg.Fft.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : State}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

def branchState (s : State) := runDecoded direction s

theorem branch_effect (h : Running c s) (pc : s.pc = c.base + 120#64)
    (flag : c.req.inverse = true) :
    (branchState s).pc = c.base + 124#64 ∧
    (branchState s).mem = s.mem ∧ (branchState s).status = .Running ∧ (branchState s).sp = s.sp := by
  have x := h.regs.flag
  rw [if_pos flag] at x
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at x
  simp (config := {decide := true}) [branchState,direction_bytes,directionOps,runDecoded,
    execInstWithSvc,State.readReg,State.readReg64,State.setPC,State.advancePC,RegFile.read,x,pc,h.live,BitVec.add_assoc]

def turnEvents (inv : Bool) (s : State) :=
  if inv then decodedEvents direction s ++ decodedEvents invertIndex (branchState s) else decodedEvents direction s

theorem turn_eq (s : State) : runDecoded (adjust true) s = runDecoded invertIndex (branchState s) := by
  rw [adjust,branchState,direction_bytes]
  rfl

theorem turn_path (h : Running c s) (pc : s.pc = c.base + 120#64)
    (live : (runDecoded (adjust c.req.inverse) s).status = .Running) :
    c.Path s (turnEvents c.req.inverse s) (runDecoded (adjust c.req.inverse) s) := by
  have r := h.active.ready
  cases e : c.req.inverse with
  | false =>
    rw [e,show adjust false = direction by simp [adjust]] at live
    rw [show adjust false = direction by simp [adjust]]
    exact segment (r := .main) rfl fragments.directionOK pc r.code live
  | true =>
    have ef := branch_effect h pc e
    have front : c.Path s (decodedEvents direction s) (branchState s) :=
      segment (r := .main) rfl fragments.directionOK pc r.code ef.2.2.1
    have r := (h.active.same front ef.2.1).ready
    rw [e,turn_eq] at live
    rw [turn_eq]
    have back : c.Path (branchState s) (decodedEvents invertIndex (branchState s)) (runDecoded invertIndex (branchState s)) :=
      segment (r := .main) rfl fragments.invertIndexOK ef.1 r.code live
    exact front.append back

theorem turn_trace (h : Running c s) {d : Context} (k : Running d t)
    (ps : s.pc = c.base + 120#64) (pt : t.pc = d.base + 120#64)
    (base : c.base = d.base) (inv : c.req.inverse = d.req.inverse) (sp : s.sp = t.sp) :
    turnEvents c.req.inverse s = turnEvents d.req.inverse t ∧ (turnEvents c.req.inverse s).length ≤ 7 := by
  obtain ⟨eq,cost⟩ := direction_trace h k (by rw [ps,pt,base]) sp inv
  rw [← inv]
  cases e : c.req.inverse
  · exact ⟨eq,cost.trans (by decide)⟩
  · have a := branch_effect h ps e
    have b := branch_effect k pt (inv.symm.trans e)
    obtain ⟨same,le⟩ := invert_trace (s := branchState s) (t := branchState t) (by rw [a.1,b.1,base]) (by rw [a.2.2.2,b.2.2.2,sp])
    simp only [turnEvents,if_true,List.length_append]
    exact ⟨by rw [eq,same],Nat.add_le_add cost le⟩

#print axioms turn_path
#print axioms turn_trace
end Crypto.Kzg.Fft.ARM64
