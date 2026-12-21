import Proofs.KzgVerifyCellKzgProofBatch.X86PowerSelect

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
open Blocks (Context Installed)
open Crypto.Baseline (Region Address)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell base location free)
open VerifyBlobKzgProofBatch.Weights (Literal)
open EthLib.Cryptography.Bls (Fr)
open X86
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Kzg.FrInverse.X86_64 (copyOne copies_one_effect insertedLiteral)
open Crypto.Kzg.FrPow.X86_64 (initialized_words inserted_regs inserted_pc inserted_live)

def initial (s : Cpu) := execute selectOps s
def seeded (s : Cpu) := execute (code .seed) s

structure Seed (c : Context) (l : Layout) (v : Input) (k : Stack) (s : Cpu) : Prop where
  pc : s.rip = c.base + 822#64
  image : Installed c s
  room : Table.Room l v k
  pos : 0 < v.commitments.size
  dest : s.mem.readSize .q (s.regs.get .rsp + 40#64) = (cell l v 0).base
  pool : Literal (byteView s.mem) (literal c.base) (l.scratch v)
  live : s.ms = none
  sp : s.regs.get .rsp = k.body
  rights : Grants c .seed s

variable {c : Context} {l : Layout} {v : Input} {k : Stack} {s t : Cpu} {x : Fr}

def counter (s : Cpu) := s.regs.get .rsp + 104#64
def copied (s : Cpu) := insertedLiteral (initial s)

theorem Seed.effect (h : Seed c l v k s) :
    Arrays.Keep s (seeded s) ∧ (seeded s).rip = c.base + 876#64 ∧
    (seeded s).mem = (copied s).mem.writeSize .q (counter s) 1#64 ∧
    BatchInverse.Stored (cell l v 0) (byteView s.mem) (byteView (copied s).mem)
      (BatchInverse.residue (byteView s.mem) (literal c.base)) := by
  obtain ⟨a,b,pc,mem,sp,live,keep⟩ := selected s _ h.pc h.live
  rw [h.dest] at b
  have ok := (location h.room h.pos).1
  have store := initialized_words (initial s) (by unfold initial; rw [a]; exact h.pool.valid)
    (by unfold initial; rw [b]; exact ok) (by unfold initial; rw [a,b]; exact free h.room h.pos h.pool)
  have finish : seeded s = execute reset (copied s) := by
    rw [seeded,composition,execute_append,execute_append,copies_one_effect _ live]
    rfl
  have stack : (copied s).regs.get .rsp = s.regs.get .rsp :=
    (inserted_regs _ .rsp (by decide)).trans sp
  obtain ⟨ram,regs,last,good⟩ := reset_effect (copied s) ((inserted_live _).trans live)
  rw [finish]
  refine ⟨keep.trans ?_,?_,?_,?_⟩
  · unfold Arrays.Keep
    rw [regs,good,live]
    simp (disch := decide) only [copied,initial,inserted_regs,and_self]
  · rw [last,copied,inserted_pc,initial,pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  · rw [ram,stack,counter]
  · unfold initial at store
    rw [a,b,mem] at store
    rw [copied,initial,store]
    exact BatchInverse.stored_copy _ _ ok rfl _

#print axioms Seed.effect
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
