import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSeedTrace
import Proofs.KzgVerifyCellKzgProofBatch.RISCVPowerCopy

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
open Blocks (Context Installed Path)
open Crypto.Baseline (Region Address)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell base location free)
open VerifyBlobKzgProofBatch.Weights (Literal)
open EthLib.Cryptography.Bls (Fr)
open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64 (execute Op)
open Crypto.BlsXmd.RISCV64 (li ins lift)
open VerifyBlobKzgProofBatch.RISCV64.Seed (copies tick advance written)
open Crypto.BlsG1Neg (copied_words_memory)

variable {c : Context} {l : Layout} {v : Input} {k : Stack} {s t : CPU}

open Crypto.Poly1305.RISCV64 (observations)
open Crypto.BlsXmd.RISCV64 (mov add)
open VerifyBlobKzgProofBatch.RISCV64.Seed (cycleLog cycle_log_eq cycleOps_trace)

attribute [local irreducible] copies

def seedEvents (s : CPU) := observations (code .seed) s ++ cycleLog (initial s) 4 ++
  observations (code .init) (copies (initial s) 4)

theorem Seed.cursor (h : Seed c l v k s) (i : Nat) (le : i ≤ 4) :
    let u := copies (initial s) i
    u.pc = c.base + (if i = 4 then 572#64 else 554#64) ∧
    u.reg 29 = literal c.base + BitVec.ofNat 64 (8 * i) ∧
    u.reg 30 = (cell l v 0).base + BitVec.ofNat 64 (8 * i) ∧ u.reg 2 = s.reg 2 := by
  obtain ⟨a,b,_,count,pc,_,keep⟩ := selected s _ h.pc
  obtain ⟨pos,src,dst,stk⟩ := VerifyBlobKzgProofBatch.RISCV64.Seed.advance (initial s) i count le
  unfold initial at *
  rw [h.dest] at b
  refine ⟨?_,src.trans (congrArg (· + _) a),dst.trans (congrArg (· + _) b),stk.trans keep.1⟩
  rw [pos,pc,BitVec.add_assoc]
  split <;> rfl


theorem Seed.path (h : Seed c l v k s) (i : Nat) (le : i ≤ 4) :
    Path c s (observations (code .seed) s ++ cycleLog (initial s) i) (copies (initial s) i) := by
  induction i with
  | zero =>
    rw [cycleLog,List.append_nil,copies]
    exact replay (c := c) .seed s h.pc h.image h.front
  | succ i ih =>
    have path := ih (by omega)
    have pc := (h.cursor i (by omega)).1
    rw [if_neg (by omega)] at pc
    have part := replay (c := c) .copy _ pc (Blocks.keep path h.image) (h.middle i (by omega))
    rw [cycleLog,← List.append_assoc,copies,← VerifyBlobKzgProofBatch.RISCV64.Seed.step]
    exact path.append part

theorem Seed.run (h : Seed c l v k s) : Path c s (seedEvents s) (seeded s) := by
  have path := h.path 4 (by decide)
  exact path.append (replay (c := c) .init _ (h.cursor 4 (by decide)).1 (Blocks.keep path h.image) h.last)

theorem selectOps_trace (s t : CPU) (pc : s.pc = t.pc)
    (sp : s.reg 2 = t.reg 2) :
    observations (code .seed) s = observations (code .seed) t := by
  simp [CPU.reg] at sp
  simp (config := {decide := true}) [observations,code,ins,lift,mov,add,li,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,pc,sp]

theorem Seed.middle_trace (h : Seed c l v k s) (g : Seed c l v k t)
    (i : Nat) (le : i ≤ 4) : cycleLog (initial s) i = cycleLog (initial t) i := by
  apply cycle_log_eq
  intro j lt
  have bound : j ≤ 4 := Nat.le_trans (Nat.le_of_lt lt) le
  have left := h.cursor j bound
  have right := g.cursor j bound
  exact cycleOps_trace (copies (initial s) j) (copies (initial t) j)
    (left.1.trans right.1.symm) (left.2.1.trans right.2.1.symm) (left.2.2.1.trans right.2.2.1.symm)

theorem Seed.trace (h : Seed c l v k s) (g : Seed c l v k t) (stack : s.reg 2 = t.reg 2) :
    seedEvents s = seedEvents t := by
  rw [seedEvents,seedEvents,selectOps_trace _ _ (h.pc.trans g.pc.symm) stack,h.middle_trace g 4 (by decide)]
  have pc := (h.cursor 4 (by decide)).1.trans (g.cursor 4 (by decide)).1.symm
  exact congrArg (List.append _) (congrArg (fun p => [[Crypto.RISCV64.Access.fetch p 2]]) pc)

theorem Seed.paired (h : Seed c l v k s) (g : Seed c l v k t) (sp : s.reg 2 = t.reg 2) :
    ∃ log, Path c s log (seeded s) ∧ Path c t log (seeded t) ∧ log.length = 31 :=
  ⟨_,h.run,(h.trace g sp).symm ▸ g.run,rfl⟩

#print axioms Seed.trace
#print axioms Seed.run
#print axioms Seed.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
