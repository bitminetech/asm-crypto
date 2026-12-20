import Proofs.KzgVerifyBlobKzgProofBatch.X86PacketCountOps

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketCount
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)
open Crypto.Kzg.Challenge.X86_64 (store_imm_q)

open Differences (pairs Sums Counted)

structure Start (ctx : Context) (r : Region) (s : Cpu) : Prop where
  pc : s.rip = ctx.base + 1457#64
  work : s.regs.get .r14 = r.base + 8#64
  profile : ctx.profile ∈ Calls.profiles ctx.adx
  image : Crypto.X86_64.FieldReplay.loaded (Calls.bytes ctx.adx ctx.profile) ctx.base s
  text : Crypto.X86_64.Linked.CodeAuthority (Calls.bytes ctx.adx ctx.profile) ctx.base ctx.auth
  live : s.ms = none
  ready : Crypto.Kzg.CellChallenge.X86_64.Ready ctx.auth s ops

variable {ctx : Context} {s t : Cpu} {r : Region} {v : Input} {a : Batch}

theorem Start.run (h : Start ctx r s) :
    Crypto.X86_64.Linked.LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth s (log s) (cpu s) := by
  obtain ⟨_,path,_,obs⟩ := Block.replay_sequence (linked ctx.adx h.profile) h.pc h.text h.image h.ready
  rw [obs] at path
  exact path

theorem Start.state (h : Start ctx r s) :
    (cpu s).rip = ctx.base + 1472#64 ∧ PointArgs.sp (cpu s) = PointArgs.sp s ∧
    (cpu s).regs.get .r12 = pairs r ∧ (cpu s).regs.get .r14 = r.base + 8#64 ∧
    (byteView (cpu s).mem) = (byteView s.mem).write64 (pairs r) 2#64 := by
  obtain ⟨last,sp,dst,work,ram⟩ := effect s h.live
  have eq : s.regs.get .r14 + 524928#64 = pairs r := by rw [h.work,BitVec.add_assoc];rfl
  rw [eq] at dst ram
  refine ⟨?_,sp,dst,work.trans h.work,ram⟩
  rw [last,h.pc,BitVec.add_assoc]
  rfl

theorem Start.trace (h : Start ctx r s) (g : Start ctx r t)
    (_stack : PointArgs.sp s = PointArgs.sp t) : log s = log t := by
  have pc := h.pc.trans g.pc.symm
  have work := h.work.trans g.work.symm
  simp only [log,ops,eventsFor]
  rw [Crypto.Poly1305.X86_64.lea_word_effect _ _ _ _ _ h.live,
    Crypto.Poly1305.X86_64.lea_word_effect _ _ _ _ _ g.live]
  simp [Crypto.Kzg.CellChallenge.X86_64.observes,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    Crypto.Poly1305.X86_64.leaWord,
    Ea.addr,Ea.offset,fromReg,Size.bytes,pc,work]

theorem length (s : Cpu) : (log s).length ≤ 5 := by
  change 2 ≤ 5
  decide

#print axioms Start.run
#print axioms Start.state
#print axioms Start.trace
#print axioms length
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketCount
