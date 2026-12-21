import Proofs.KzgVerifyCellKzgProofBatch.X86RowRights

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3700000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Commitments
open Entrance.Blocks (Context)
open Entrance.Rows
open Entrance (stack)
open Entrance.Search
open Crypto.BlsMillerLoop (Stack)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.BatchImages.X86_64 (record)
open X86
open Table (Prefix)
open EthLib.Cryptography.Kzg (KZGCommitment)

structure Rights (c : Context) (l : Layout) (v : Input) (k : Stack) : Prop where
  lookup : Permissions c l v k
  beginPC : canonical (c.base + 299#64) = true
  stopPC : canonical (c.base + 565#64) = true
  insertPC : canonical (c.base + 518#64) = true
  test : TestAllowed c k .commitments
  back : BackAllowed c k .commitments
  scale : Permitted c.auth [(c.base + 350#64,Spill.multiply,[⟨false,k.body+104,8⟩])]
  clear : Permitted c.auth (record (c.base + BitVec.ofNat 64 (Block.offset .reset))
    (Block.ops .reset) [[],[⟨true,k.body+96,8⟩]])

variable {c : Context} {l : Layout} {v : Input} {s t : Cpu}
  {p : Prefix} {key : KZGCommitment}

theorem Selected.place (h : Selected c l v t p key s) (a : Rights c l v (stack t)) :
    Positioned c l v (stack t) p key s := by
  obtain ⟨keep,_,_⟩ := gate_frame .commitments s
  have sp := keep.1.trans h.validated.state.bind.sp
  apply h.positioned
  · have pc : (gated .commitments s).rip = c.base + 350#64 := h.gate.position
    rw [Spill.operand,Spill.slot,sp,PermittedAccesses,pc]
    exact a.scale _ List.mem_cons_self
  · have live := keep.2.2.2.2.2.2.2.trans h.gate.live
    have rsp : (passed s).regs.get .rsp = (stack t).body :=
      (Spill.effect live).2.2.2.1.trans sp
    rw [Block.Allowed,Block.accesses,Block.addr,rsp]
    exact a.clear

theorem Selected.continueRow (h : Selected c l v t p key s) (a : Rights c l v (stack t)) :
    Continue c l v (stack t) p key s := by
  have pos := h.place a
  apply pos.granted a.lookup a.insertPC a.beginPC
  have run : Initial c p.keys key (passed s) := by
    obtain ⟨sp,mem,_⟩ := pos.frame
    refine ⟨pos.start,?_,pos.snapshot.contents,pos.snapshot.permissions a.lookup,a.insertPC⟩
    rw [Block.count,sp,mem,Crypto.X86_64.byteView_read64]
    exact pos.table.count
  have start : Accepted c p.keys key s := ⟨h.gate,pos.multiply,run⟩
  obtain ⟨pc,keep,_⟩ := start.effect
  exact a.back.grants pc (keep.1.trans pos.stack)
    (keep.2.2.2.2.2.2.2.trans h.gate.live) a.beginPC

theorem Selected.advance (h : Selected c l v t p key s) (a : Rights c l v (stack t)) :
    Advance c l v t p key s := by
  have go := h.continueRow a
  obtain ⟨pc,keep,_⟩ := go.effect
  exact ⟨h,go,a.stopPC,a.test.grants pc (keep.1.trans go.stack)
    (keep.2.2.2.2.2.2.2.trans h.gate.live) a.stopPC⟩

theorem Rights.first (a : Rights c l v (stack t)) (e : Entrance.Entry l v t)
    (init : Entrance.Arrays.Initial c l v t s) : Here c l v t .empty s :=
  Here.initial init e a.stopPC (a.test.grants init.pc init.args.stack init.args.live a.stopPC)

#print axioms Selected.place
#print axioms Selected.continueRow
#print axioms Selected.advance
#print axioms Rights.first
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Commitments
