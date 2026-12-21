import Proofs.KzgVerifyCellKzgProofBatch.RISCVEarly
import Proofs.KzgVerifyCellKzgProofBatch.RISCVFinish

set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 64000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Epilogue

open Crypto.Kzg.BatchImages.RISCV64 (startCode reportShort cellJump leave)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants observations)
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.BlsXmd.RISCV64 (br)

open Blocks (Context Installed Path lower)
open Crypto.RISCV64 (Access Instruction)
open Crypto.BlsXmd.RISCV64 (li ins lift)
open Finish (status)

def mark (s : CPU) := execute status s
def finish (s : CPU) := execute (leave .cell) (mark s)
def events (s : CPU) := observations status s ++ observations (leave .cell) (mark s)

variable {c : Context} {s t : CPU}

theorem marked (pos : s.pc = c.base + 1332#64) :
    (mark s).pc = c.base + 1336#64 ∧ (mark s).reg 2 = s.reg 2 + (-176#64) ∧
    (mark s).mem = s.mem := by
  simp (config := {decide := true}) [mark,status,execute,li,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.advance,pos]
  bv_omega

structure Ready (c : Context) (s : CPU) : Prop where
  image : Installed c s
  pos : s.pc = c.base + 1332#64
  head : DataGrants (status.map lower) s
  tail : Blocks.Allowed c .restore (mark s)

theorem Ready.path (d : Ready c s) : Path c s (events s) (finish s) := by
  have m := marked d.pos
  have check : Placed.checkFragment .verify 1332 (status.map lower) = true := by decide +kernel
  have head := Placed.fragment_replay (off := 1332) (ops := status.map lower)
    check d.pos d.image.1 d.image.2 d.head
  rw [Blocks.log,Crypto.AES128CTR.RISCV64.run_core] at head
  have tail := d.tail
  have last := Blocks.step .restore (s := mark s) (c := c) m.1
    (Blocks.sameImage d.image m.2.2) tail
  exact head.append last

theorem length (s : CPU) : (events s).length = 17 := by rfl

theorem Ready.trace (d : Ready c s) (e : Ready c t)
    (stk : s.reg 2 = t.reg 2) : events s = events t := by
  obtain ⟨p,b,_⟩ := marked d.pos
  obtain ⟨q,g,_⟩ := marked e.pos
  have pc := d.pos.trans e.pos.symm
  have same := p.trans q.symm
  have post := b.trans ((congrArg (· + (-176#64)) stk).trans g.symm)
  have eq : observations status s = observations status t := by
    exact congrArg (fun p => [[Access.fetch p 2],[Access.fetch (p + 2) 2]]) pc
  rw [events,events,eq]
  have logs := ExitTrace.return_events _ _ same post
  rw [Blocks.log,Blocks.log] at logs
  rw [logs]

#print axioms Ready.trace
#print axioms marked
#print axioms Ready.path
#print axioms length
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Epilogue
