import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSeedCursor

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 800000
attribute [local irreducible] Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.copies
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Weights (cell Literal Write usable)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open EthLib.Cryptography.Bls (Fr)

open Crypto.RISCV64 (Instruction)
open Crypto.Poly1305.RISCV64 (execute CodeGrants)
open Crypto.AES128CTR.RISCV64 (observations DataGrants)
open Crypto.AES128CTR.RISCV64.Op (core)
open Crypto.BlsG1Neg (copied_words_memory)
open PointArgs (Path)

variable {ctx : Context} {r : Region} {n cap : Nat} {s t : CPU}

open Crypto.BlsXmd.RISCV64 (ins lift add li mov)
open Crypto.Poly1305.RISCV64 (Op)

theorem selectOps_trace (s t : CPU) (pc : s.pc = t.pc)
    (sp : s.reg 2 = t.reg 2) :
    observations (selectOps.map core) s = observations (selectOps.map core) t := by
  simp [CPU.reg] at sp
  simp (config := {decide := true}) [observations,Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.AES128CTR.RISCV64.Op.step,selectOps,ins,lift,mov,add,li,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,pc,sp]

#print axioms selectOps_trace

theorem cycleOps_trace (s t : CPU) (pc : s.pc = t.pc)
    (src : s.reg 29 = t.reg 29) (dst : s.reg 30 = t.reg 30) :
    observations (cycleOps.map core) s = observations (cycleOps.map core) t := by
  simp [CPU.reg] at src dst
  simp (config := {decide := true}) [observations,Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.AES128CTR.RISCV64.Op.step,cycleOps,ins,lift,add,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,CPU.write,pc,src,dst]

#print axioms cycleOps_trace

theorem reset_trace (s t : CPU) (pc : s.pc = t.pc)
    (sp : s.reg 2 = t.reg 2) :
    observations (reset.map core) s = observations (reset.map core) t := by
  simp [CPU.reg] at sp
  simp (config := {decide := true}) [observations,Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.AES128CTR.RISCV64.Op.step,reset,ins,lift,li,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,pc,sp]

#print axioms reset_trace

theorem cycle_log_eq (u v : CPU) (i : Nat)
    (each : ∀ j < i, observations (cycleOps.map core) (copies u j) =
      observations (cycleOps.map core) (copies v j)) : cycleLog u i = cycleLog v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [cycleLog,cycleLog,ih (fun j lt => each j (Nat.lt_succ_of_lt lt)),each i (Nat.lt_succ_self i)]

#print axioms cycle_log_eq

theorem Start.middle_trace (h : Start ctx r n s) (g : Start ctx r n t)
    (i : Nat) (le : i ≤ 4) : cycleLog (initial s) i = cycleLog (initial t) i := by
  apply cycle_log_eq
  intro j lt
  have bound : j ≤ 4 := Nat.le_trans (Nat.le_of_lt lt) le
  have left := h.cursor j bound
  have right := g.cursor j bound
  exact cycleOps_trace (copies (initial s) j) (copies (initial t) j)
    (left.1.trans right.1.symm) (left.2.1.trans right.2.1.symm) (left.2.2.1.trans right.2.2.1.symm)

theorem Start.tail_trace (h : Start ctx r n s) (g : Start ctx r n t) (stack : s.reg 2 = t.reg 2)
    (i : Nat) (le : i ≤ 4) :
    observations (reset.map core) (copies (initial s) i) =
    observations (reset.map core) (copies (initial t) i) := by
  have left := h.cursor i le
  have right := g.cursor i le
  exact reset_trace _ _ (left.1.trans right.1.symm) (left.2.2.2.trans (stack.trans right.2.2.2.symm))

#print axioms Start.middle_trace
#print axioms Start.tail_trace

theorem Start.trace (h : Start ctx r n s) (g : Start ctx r n t) (stack : s.reg 2 = t.reg 2) :
    events s = events t := by
  unfold events
  exact congrArg₂ (fun a b : Events => a ++ b)
    (congrArg₂ (fun a b : Events => a ++ b) (selectOps_trace s t (h.pc.trans g.pc.symm) stack)
      (h.middle_trace g 4 (by decide))) (h.tail_trace g stack 4 (by decide))

#print axioms Start.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed
