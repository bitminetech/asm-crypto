import Proofs.KzgFft.X86IndexTrace

set_option autoImplicit false
namespace Crypto.Kzg.Fft.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (step_add_operand DataGrants)
open Crypto.X86_64 (DataByte)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : Cpu}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

def branchState (s : Cpu) := execute direction s

theorem branch_effect (h : Running c s) (pc : s.rip = c.base + 139#64)
    (flag : c.req.inverse = true) :
    (branchState s).rip = c.base + 144#64 ∧
    (branchState s).mem = s.mem ∧ (branchState s).ms = none := by
  have x := h.regs.flag
  rw [if_pos flag] at x
  have valid := h.canonical_at 157 (by decide)
  simp only [branchState,direction_bytes,directionOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_test_reg_reg _ _ _ h.live,step_jcc _ _ (by exact h.live) (fun _ => by
    change canonical (s.rip + 3#64 + 2#64 + 13#64) = true
    rw [pc,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    exact valid)]
  simp (config := {decide := true}) [h.live,x,Cpu.getReg,Cc.eval,Flags.logic,
    Flags.fromResult,Value.trunc,Value.writeView,Size.mask,pc,BitVec.add_assoc]

def turnEvents (inv : Bool) (s : Cpu) :=
  if inv then parentTrace direction s ++ parentTrace invertIndex (branchState s) else parentTrace direction s

theorem turn_eq (s : Cpu) : execute (adjust true) s = execute invertIndex (branchState s) := by
  rw [adjust,branchState,direction_bytes]
  rfl

theorem turn_path (h : Running c s) (pc : s.rip = c.base + 139#64)
    (live : (execute (adjust c.req.inverse) s).ms = none) :
    c.Path s (turnEvents c.req.inverse s) (execute (adjust c.req.inverse) s) := by
  have r := h.active.ready
  cases e : c.req.inverse with
  | false =>
    rw [e,show adjust false = direction by simp [adjust]] at live
    rw [show adjust false = direction by simp [adjust]]
    exact .main (fragment_replay (fragments c.adx).directionOK pc r.code r.rights (by rw [direction_bytes]; exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩) live)
  | true =>
    have ef := branch_effect h pc e
    have front : c.Path s (parentTrace direction s) (branchState s) :=
      .main (fragment_replay (fragments c.adx).directionOK pc r.code r.rights (by rw [direction_bytes]; exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩) ef.2.2)
    have r := (h.active.same front ef.2.1).ready
    rw [e,turn_eq] at live
    rw [turn_eq]
    have back : c.Path (branchState s) (parentTrace invertIndex (branchState s)) (execute invertIndex (branchState s)) :=
      .main (fragment_replay (fragments c.adx).invertIndexOK ef.1 r.code r.rights (by rw [invertIndex_bytes]; exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩) live)
    exact front.append back

theorem turn_trace (h : Running c s) {d : Context} (k : Running d t)
    (ps : s.rip = c.base + 139#64) (pt : t.rip = d.base + 139#64)
    (base : c.base = d.base) (inv : c.req.inverse = d.req.inverse) :
    turnEvents c.req.inverse s = turnEvents d.req.inverse t ∧ (turnEvents c.req.inverse s).length ≤ 7 := by
  obtain ⟨eq,cost⟩ := direction_trace h k (by rw [ps,pt,base]) inv
  rw [← inv]
  cases e : c.req.inverse
  · exact ⟨eq,cost.trans (by decide)⟩
  · have a := branch_effect h ps e
    have b := branch_effect k pt (inv.symm.trans e)
    obtain ⟨same,le⟩ := invert_trace (s := branchState s) (t := branchState t) (by rw [a.1,b.1,base]) a.2.2 b.2.2
    simp only [turnEvents,if_true,List.length_append]
    exact ⟨by rw [eq,same],Nat.add_le_add cost le⟩

#print axioms turn_path
#print axioms turn_trace
end Crypto.Kzg.Fft.X86_64
