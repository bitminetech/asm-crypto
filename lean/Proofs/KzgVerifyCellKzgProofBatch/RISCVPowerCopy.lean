import Proofs.KzgVerifyCellKzgProofBatch.RISCVPowerSelect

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

def initial (s : CPU) := execute selectOps s
def seeded (s : CPU) := execute (code .init) (copies (initial s) 4)

structure Seed (c : Context) (l : Layout) (v : Input) (k : Stack) (s : CPU) : Prop where
  pc : s.pc = c.base + 536#64
  image : Installed c s
  room : Table.Room l v k
  pos : 0 < v.commitments.size
  dest : s.mem.read64 (s.reg 2 + 40#64) = (cell l v 0).base
  pool : Literal s.mem (literal c.base) (l.scratch v)
  front : Grants c .seed s
  middle : ∀ i < 4, Grants c .copy (copies (initial s) i)
  last : Grants c .init (copies (initial s) 4)

variable {c : Context} {l : Layout} {v : Input} {k : Stack} {s t : CPU} {x : Fr}

private theorem reset (u : CPU) :
    execute (code .init) u = (u.put 25 1#64).advance 2 := by
  simp (config := {decide := true}) [code,execute,ins,lift,li,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.reg,CPU.advance,CPU.put]

private theorem unchanged (s : CPU) (n : Nat) :
    Arrays.Keep s (copies s n) ∧ (copies s n).reg 26 = s.reg 26 := by
  induction n with
  | zero => simp [copies,Arrays.Keep]
  | succ n ih =>
    rw [copies]
    exact ⟨ih.1.trans (by simp (config := {decide := true}) [Arrays.Keep,tick,CPU.put,CPU.reg,CPU.write]),
      Eq.trans (by simp (config := {decide := true}) [tick,CPU.put,CPU.reg,CPU.write]) ih.2⟩

private theorem initialized (s : CPU) :
    let u := execute (code .init) s
    Arrays.Keep s u ∧ u.pc = s.pc + 2#64 ∧ u.reg 26 = s.reg 26 ∧ u.reg 25 = 1#64 ∧ u.mem = s.mem := by
  rw [reset]
  simp (config := {decide := true}) [Arrays.Keep,CPU.put,CPU.advance,CPU.reg]

attribute [local irreducible] copies

theorem Seed.effect (h : Seed c l v k s) :
    Arrays.Keep s (seeded s) ∧ (seeded s).pc = c.base + 574#64 ∧
    (seeded s).reg 26 = (cell l v 0).base ∧ (seeded s).reg 25 = 1#64 ∧
    BatchInverse.Stored (cell l v 0) s.mem (seeded s).mem
      (BatchInverse.residue s.mem (literal c.base)) := by
  obtain ⟨a,b,d,count,pc,mem,keep⟩ := selected s _ h.pc
  rw [h.dest] at b d
  have ok := (location h.room h.pos).1
  have copy := written (initial s)
  change (execute selectOps s).reg 29#5 = _ at a
  change (execute selectOps s).reg 30#5 = _ at b
  unfold initial at copy
  rw [a,b,mem,copied_words_memory 4 s.mem (literal c.base) (cell l v 0).base
    h.pool.valid ok (free h.room h.pos h.pool)] at copy
  obtain ⟨kept,dest⟩ := unchanged (initial s) 4
  have position := (VerifyBlobKzgProofBatch.RISCV64.Seed.advance (initial s) 4 count (by decide)).1
  obtain ⟨k2,pos,dest2,index,ram⟩ := initialized (copies (initial s) 4)
  rw [seeded]
  refine ⟨keep.trans (kept.trans k2),?_,dest2.trans (dest.trans d),index,?_⟩
  · rw [pos,position,initial,pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  · rw [ram,initial,copy]
    exact BatchInverse.stored_copy _ _ ok rfl _

#print axioms Seed.effect
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
