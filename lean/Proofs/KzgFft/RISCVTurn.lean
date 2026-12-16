import Proofs.KzgFft.RISCVIndexTrace

set_option autoImplicit false
namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.Kzg.Fft.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode observations DataGrants scalar)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : CPU}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

def branchState (s : CPU) := runCode direction s

theorem branch_effect (h : Running c s) (pc : s.pc = c.base + 102#64)
    (flag : c.req.inverse = true) :
    (branchState s).pc = c.base + 106#64 ∧
    (branchState s).mem = s.mem ∧ True := by
  have x := h.regs.flag
  rw [if_pos flag] at x
  simp (config := {decide := true}) [CPU.reg] at x
  simp (config := {decide := true}) [branchState,direction_bytes,directionOps,runCode,
    Crypto.RISCV64.Branch.taken,x,pc,BitVec.add_assoc,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,Crypto.X25519.Invert.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.write,
    Crypto.RISCV64.Width.store,CPU.reg]

def turnEvents (inv : Bool) (s : CPU) :=
  if inv then observations direction s ++ observations invertIndex (branchState s) else observations direction s

theorem turn_eq (s : CPU) : runCode (adjust true) s = runCode invertIndex (branchState s) := by
  rw [adjust,branchState,direction_bytes]
  rfl

theorem turn_path (h : Running c s) (pc : s.pc = c.base + 102#64)
    (live : True) :
    c.Path s (turnEvents c.req.inverse s) (runCode (adjust c.req.inverse) s) := by
  have r := h.active.ready
  cases e : c.req.inverse with
  | false =>

    rw [show adjust false = direction by simp [adjust]]
    exact Linked.fragment_replay (main_checked c.base fragments.directionOK) pc r.code r.exec (by rw [direction_bytes]; exact ⟨rfl,trivial⟩)
  | true =>
    have ef := branch_effect h pc e
    have front : c.Path s (observations direction s) (branchState s) :=
      Linked.fragment_replay (main_checked c.base fragments.directionOK) pc r.code r.exec (by rw [direction_bytes]; exact ⟨rfl,trivial⟩)
    have r := (h.active.same front ef.2.1).ready

    rw [turn_eq]
    have back : c.Path (branchState s) (observations invertIndex (branchState s)) (runCode invertIndex (branchState s)) :=
      Linked.fragment_replay (main_checked c.base fragments.invertIndexOK) ef.1 r.code r.exec (by rw [invertIndex_bytes]; exact ⟨rfl,rfl,rfl,trivial⟩)
    exact front.append back

theorem turn_trace (h : Running c s) {d : Context} (k : Running d t)
    (ps : s.pc = c.base + 102#64) (pt : t.pc = d.base + 102#64)
    (base : c.base = d.base) (inv : c.req.inverse = d.req.inverse) :
    turnEvents c.req.inverse s = turnEvents d.req.inverse t ∧ (turnEvents c.req.inverse s).length ≤ 7 := by
  obtain ⟨eq,cost⟩ := direction_trace h k (by rw [ps,pt,base]) inv
  rw [← inv]
  cases e : c.req.inverse
  · exact ⟨eq,cost.trans (by decide)⟩
  · have a := branch_effect h ps e
    have b := branch_effect k pt (inv.symm.trans e)
    obtain ⟨same,le⟩ := invert_trace (s := branchState s) (t := branchState t) (by rw [a.1,b.1,base])
    simp only [turnEvents,if_true,List.length_append]
    exact ⟨by rw [eq,same],Nat.add_le_add cost le⟩

#print axioms turn_path
#print axioms turn_trace
end Crypto.Kzg.Fft.RISCV64
