import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketBuilt
import Proofs.KzgVerifyCellKzgProofBatch.PacketPreserve
import Proofs.KzgVerifyCellKzgProofBatch.RISCVFinish

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (observations)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix)
open Crypto.Kzg.VerifyImpl.RISCV64 (cycleEvents)

variable {c : Context} {l : Layout} {v : Input} {s t u w : CPU} {a : Values}

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.BlsPairingCheck.RISCV64 (Call buffers memory Allowed instructionBound)
open EthLib.Cryptography.Kzg (KZGCommitment KZGProof CosetEvals)
variable {z y : CPU} {p : Address}
variable {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

theorem Here.check (h : Here c .check l v p s) :
    let t := entered c .check s
    t.reg 10 = Assembly.pairs (l.scratch v) ∧
    t.reg 11 = (slot (l.scratch v) 269864 4608).base ∧
    t.reg 12 = l.result ∧ t.reg 2 = p + 176#64 ∧
    rest t = c.base + 1332#64 := by
  obtain ⟨_,ret,sp,_,_,_,_,a,b,d⟩ := launch_regs c .check (args .check s)
  obtain ⟨k,_,_,_,first,second,out⟩ := checkArgs_effect s
  rw [h.bank.work,BitVec.add_assoc] at second
  rw [h.packet] at first
  rw [h.bank.out] at out
  have frame : (args .check s).reg 2 = p + 176#64 := k.trans (by rw [h.bank.sp])
  dsimp only [entered]
  rw [a,b,d,sp,frame]
  exact ⟨first,second,out,rfl,ret⟩

attribute [local irreducible] entered
structure Check (c : Context) (l : Layout) (v : Input) (z s : CPU)
    (child : Call (CellRoutine.target Finish.site c.base)) : Prop where
  here : Here c .check l v (stack z).body s
  room : Table.Room l v (stack z)
  cpu : child.cpu = entered c .check s

variable {first other : Call (CellRoutine.target Finish.site c.base)}
variable (h : Check c l v z s first)
include h

theorem Check.fields :
    first.cpu.reg 10 = Assembly.pairs (l.scratch v) ∧
    first.cpu.reg 11 = (slot (l.scratch v) 269864 4608).base ∧
    first.cpu.reg 12 = l.result ∧
    first.cpu.reg 2 = (stack z).body + 176#64 ∧
    rest first.cpu = c.base + 1332#64 := by
  rw [h.cpu]
  exact h.here.check

theorem Check.call (packet : Packet (Assembly.pairs (l.scratch v)) s.mem v a) :
    Finish.AtCall l v a c.base first := by
  have data : Packet (Assembly.pairs (l.scratch v)) (memory first.cpu) v a := by
    rw [h.cpu]
    exact Assembly.preserve h.room (h.here.stackOnly) packet
  obtain ⟨one,second,out,_,ret⟩ := h.fields
  refine ⟨?_,data,ret⟩
  rw [buffers,one,second,out,data.count]
  rfl

theorem Check.paired (g : Check c l v y t other) (same : stack z = stack y)
    (valid : Values.Valid v cs es ps a)
    (one : Packet (Assembly.pairs (l.scratch v)) s.mem v a)
    (two : Packet (Assembly.pairs (l.scratch v)) t.mem v a)
    (left : first.Environment) (right : other.Environment) :
    ∃ u z events, events.length ≤ instructionBound 2 ∧ first.Run left events u ∧ other.Run right events z ∧
      first.Result u ∧ other.Result z ∧ Allowed first.sc events ∧ Allowed other.sc events ∧
      (u.pc = c.base + 1332#64 ∧ Finish.Answer l v u) ∧ (z.pc = c.base + 1332#64 ∧ Finish.Answer l v z) := by
  exact Finish.paired valid (h.call one) (g.call two)
    (by rw [h.fields.2.2.2.1,g.fields.2.2.2.1,same]) left right

#print axioms Here.check
#print axioms Check.fields
#print axioms Check.call
#print axioms Check.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
