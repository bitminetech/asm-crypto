import Proofs.KzgVerifyBlobKzgProofBatch.X86PacketPadReplay

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketPad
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

open Differences (pairs)
open Crypto.HMACSHA256.ARM64 (writeWords)

def cpu (s : Cpu) := execute padCode s
def log (s : Cpu) : Events := eventsFor padCode s

structure Start (ctx : Context) (r : Region) (s : Cpu) : Prop where
  pc : s.rip = ctx.base + 2198#64
  dst : s.regs.get .r12 = pairs r
  profile : ctx.profile ∈ Calls.profiles ctx.adx
  image : Crypto.X86_64.FieldReplay.loaded (Calls.bytes ctx.adx ctx.profile) ctx.base s
  text : Crypto.X86_64.Linked.CodeAuthority (Calls.bytes ctx.adx ctx.profile) ctx.base ctx.auth
  live : s.ms = none
  ready : Crypto.Kzg.CellChallenge.X86_64.Ready ctx.auth s padCode

variable {ctx : Context} {s t : Cpu} {r : Region}

theorem Start.run (h : Start ctx r s) :
    Crypto.X86_64.Linked.LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth s (log s) (cpu s) := by
  obtain ⟨_,path,_,obs⟩ := Block.replay_sequence (image := Calls.bytes ctx.adx ctx.profile)
    (ops := padCode) (off := 2198) (pad_checked ctx.adx h.profile) h.pc h.text h.image h.ready
  rw [obs] at path
  exact path

theorem Start.state (h : Start ctx r s) :
    (cpu s).rip = ctx.base + 2250#64 ∧ PointArgs.sp (cpu s) = PointArgs.sp s ∧
    (byteView (cpu s).mem) = writeWords (byteView s.mem) (pairs r + 824#64) (fun _ => 0#64) 6 := by
  obtain ⟨ram,_,last,keep⟩ := pad_effect s h.live
  rw [h.dst] at ram
  refine ⟨?_,keep .rsp (by decide) (by decide),ram⟩
  unfold cpu
  rw [last,h.pc,BitVec.add_assoc]
  rfl

theorem Start.trace (h : Start ctx r s) (g : Start ctx r t)
    (_stack : PointArgs.sp s = PointArgs.sp t) : log s = log t :=
  pad_same s t h.live g.live (h.pc.trans g.pc.symm) (h.dst.trans g.dst.symm)

theorem length (s : Cpu) : (log s).length ≤ 26 := by
  change 14 ≤ 26
  decide

#print axioms Start.run
#print axioms Start.state
#print axioms Start.trace
#print axioms length
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketPad
