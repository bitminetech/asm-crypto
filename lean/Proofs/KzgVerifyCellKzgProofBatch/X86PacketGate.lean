import Proofs.KzgVerifyCellKzgProofBatch.X86PacketBuilt
import Proofs.KzgVerifyCellKzgProofBatch.PacketPreserve
import Proofs.KzgVerifyCellKzgProofBatch.X86Finish

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open X86 Crypto.X86_64

variable {c : Context} {l : Layout} {v : Input} {s t u w : Cpu} {a : Values}

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.BlsPairingCheck.X86_64 (Call buffers memory Allowed instructionBound)
open EthLib.Cryptography.Kzg (KZGCommitment KZGProof CosetEvals)
variable {z y : Cpu} {p : Address}
variable {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

theorem Here.check (h : Here c .check l v p s)
    (saved : s.mem.readSize .q (p + 256#64) = l.result) :
    let t := entered c .check s
    t.regs.get .rdi = Assembly.pairs (l.scratch v) ∧
    t.regs.get .rsi = (slot (l.scratch v) 269864 4608).base ∧
    t.regs.get .rdx = l.result ∧ t.regs.get .rsp = p - 8#64 ∧
    rest t = c.base + 2322#64 := by
  obtain ⟨_,ret,sp,_,_,_,a,b,d⟩ := launch_regs c .check (args .check s)
  obtain ⟨k,_,_,_,first,second,out⟩ := checkArgs_effect s h.bank.live
  rw [h.bank.work,BitVec.add_assoc] at second
  rw [h.packet] at first
  rw [h.bank.sp,saved] at out
  have frame : (args .check s).regs.get .rsp = p := k.1.trans h.bank.sp
  dsimp only [entered]
  rw [a,b,d,sp,frame]
  exact ⟨first,second,out,rfl,ret⟩

open Crypto.BlsG2Double.X86_64 (FeatureProfile)
variable [FeatureProfile]
attribute [local irreducible] entered
structure Check (c : Context) (l : Layout) (v : Input) (z s : Cpu)
    (child : Call (CellRoutine.target Finish.site c.base)) : Prop where
  here : Here c .check l v (stack z).body s
  room : Table.Room l v (stack z)
  saved : s.mem.readSize .q ((stack z).body + 256#64) = l.result
  cpu : child.cpu = entered c .check s
  profile : FeatureProfile.accelerated = c.adx
  subscope : ∀ {sc : Crypto.Baseline.BorrowScope}, Crypto.HMACSHA256.X86_64.ScopedAuthority sc c.auth →
    Crypto.HMACSHA256.X86_64.ScopedAuthority sc child.auth

variable {first other : Call (CellRoutine.target Finish.site c.base)}
variable (h : Check c l v z s first)
include h

theorem Check.fields :
    first.cpu.regs.get .rdi = Assembly.pairs (l.scratch v) ∧
    first.cpu.regs.get .rsi = (slot (l.scratch v) 269864 4608).base ∧
    first.cpu.regs.get .rdx = l.result ∧
    first.cpu.regs.get .rsp = (stack z).body - 8#64 ∧
    rest first.cpu = c.base + 2322#64 := by
  rw [h.cpu]
  exact h.here.check h.saved

theorem Check.call (packet : Packet (Assembly.pairs (l.scratch v)) (byteView s.mem) v a) :
    Finish.AtCall l v a c.base first := by
  have data : Packet (Assembly.pairs (l.scratch v)) (memory first.cpu) v a := by
    rw [h.cpu]
    exact Assembly.preserve h.room (h.here.stackOnly h.room) packet
  obtain ⟨one,second,out,_,ret⟩ := h.fields
  refine ⟨?_,data,ret⟩
  rw [buffers,one,second,out,data.count]
  rfl

theorem Check.paired (g : Check c l v y t other) (same : stack z = stack y)
    (valid : Values.Valid v cs es ps a)
    (one : Packet (Assembly.pairs (l.scratch v)) (byteView s.mem) v a)
    (two : Packet (Assembly.pairs (l.scratch v)) (byteView t.mem) v a)
    (left : first.Environment) (right : other.Environment) :
    ∃ u z events, events.length ≤ instructionBound 2 ∧ first.Run left events u ∧ other.Run right events z ∧
      first.Result u ∧ other.Result z ∧ Allowed first.sc events ∧ Allowed other.sc events ∧
      (u.rip = c.base + 2322#64 ∧ Finish.Answer l v u) ∧ (z.rip = c.base + 2322#64 ∧ Finish.Answer l v z) := by
  exact Finish.paired valid (h.call one) (g.call two)
    (by rw [h.fields.2.2.2.1,g.fields.2.2.2.1,same]) left right

#print axioms Here.check
#print axioms Check.fields
#print axioms Check.call
#print axioms Check.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
