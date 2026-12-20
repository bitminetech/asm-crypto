import Proofs.KzgVerifyBlobKzgProofBatch.X86PacketSetupStart

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketFront
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open PacketSetup (first second third Kind)

def target (ctx : Context) (p : Kind) :=
  Dispatch.target ctx.profile (PacketSetup.call ctx.adx p) ctx.base
def link (ctx : Context) (p : Kind) :=
  Dispatch.link 5 (PacketSetup.call ctx.adx p) ctx.base
def entry (ctx : Context) (p : Kind) (s : Cpu) :=
  PacketSetup.launch ctx.adx p ctx.profile ctx.base s
def headLog (ctx : Context) (p : Kind) (s : Cpu) :=
  PacketSetup.fullLog ctx.adx p ctx.profile s

structure Front (ctx : Context) (r : Region) (cfg out : Address) (p : Kind) (s : Cpu) where
  start : PacketSetup.Start p r cfg out ctx.profile ctx.base ctx.adx ctx.auth s
  cpu : Cpu
  actual : cpu = entry ctx p s

variable {ctx : Context} {r : Region} {cfg out : Address} {p : Kind} {s t : Cpu} {row : Values}
    {v : Input} {a : Batch}

theorem Front.keeps (h : Front ctx r cfg out p s) (q : Address) (hit : r.Contains q) :
    (byteView h.cpu.mem).cells q = (byteView s.mem).cells q := by
  rw [h.actual,entry,h.start.enter.2.2.2.2.2.2.2.1,Crypto.X86_64.byteView_write64]
  exact BlsPairingCheck.outside_store _ _ h.start.safe q (fun bad => h.start.free q ⟨bad,hit⟩)

theorem Front.enter (h : Front ctx r cfg out p s) :
    Crypto.X86_64.Linked.LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth s (headLog ctx p s) h.cpu ∧
    h.cpu.rip = target ctx p ∧ h.cpu.mem.readSize .q (PointArgs.sp h.cpu) = link ctx p ∧
    h.cpu.regs.get .rdi = first r cfg p ∧
    h.cpu.regs.get .rsi = second r p ∧
    h.cpu.regs.get .rdx = third s out p ∧
    PointArgs.sp h.cpu = PointArgs.sp s - 8#64 ∧ h.cpu.ms = none := by
  rw [h.actual]
  obtain ⟨path,pos,ret,src,arg,dst,stack,_,live⟩ := h.start.enter
  exact ⟨path,pos,ret,src,arg,dst,stack,live⟩

theorem Front.stack (h : Front ctx r cfg out p s) :
    PointArgs.sp h.cpu = PointArgs.sp s - 8#64 :=
  h.enter.2.2.2.2.2.2.1

theorem Front.pair (h : Front ctx r cfg out p s) (g : Front ctx r cfg out p t)
    (same : PointArgs.sp s = PointArgs.sp t) :
    headLog ctx p s = headLog ctx p t ∧ PointArgs.sp h.cpu = PointArgs.sp g.cpu :=
  ⟨h.start.trace g.start same,by rw [h.stack,g.stack,same]⟩

theorem length (ctx : Context) (p : Kind) (s : Cpu) : (headLog ctx p s).length ≤ 8 := by
  cases p
  · change 3 ≤ 8;decide
  · change 4 ≤ 8;decide

#print axioms Front.keeps
#print axioms Front.enter
#print axioms Front.stack
#print axioms Front.pair
#print axioms length
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketFront
