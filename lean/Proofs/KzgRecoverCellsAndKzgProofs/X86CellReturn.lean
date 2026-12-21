import Proofs.KzgRecoverCellsAndKzgProofs.X86CellVisit

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)

open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open CellRow (Checked make)
open Parse (child target Start)
open Crypto.Kzg.BlobToPoly.X86_64 (CellVerifierSite SerialResult)
open Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Parse (ParserGrant)
open Crypto.X86_64 (byteView)

variable {c : Context} {l : Layout} {v : Input} {u w s t z q : Cpu}
  {ys : List CosetEvals} {y : CosetEvals} {xs args body : List Crypto.X86_64.Event}


def following (s : Cpu) := again (gated s)

structure Post (c : Context) (s : Cpu) : Prop where
  image : Installed c s
  test : Grants c .result s
  back : s.regs.get .rax = 0 → Grants c .back (gated s)
  next : s.regs.get .rax = 0 → Grants c .test (following s)
  restore : canonical (c.base + 1339#64) = true
  restart : canonical (c.base + 182#64) = true

def gateEvents (s : Cpu) := rangeEvents (code .result) s
def backEvents (s : Cpu) := rangeEvents (code .back) (gated s)

attribute [local irreducible] tested

theorem Visit.path (h : Visit c l v u ys s xs args body z) (p : Post c z) :
    Path c z (gateEvents z) (gated z) := by
  have run := replay .result _ h.answer.1 p.image p.test
  have target : canonical (z.rip + 1121#64) = true := by
    rw [h.answer.1,BitVec.add_assoc];exact p.restore
  have val : z.regs.get .rax = 0 ∨ z.regs.get .rax = 10 := by
    rcases h.outcome with ⟨_,zero,_⟩ | ⟨bad,_⟩
    · exact .inl zero
    · exact .inr bad
  rwa [gate _ h.row.live target val] at run

theorem Visit.advance (h : Visit c l v u ys s xs args body z) (p : Post c z)
    (zero : z.regs.get .rax = 0) (done : Checked l v (ys ++ [y]) (byteView z.mem)) :
    Path c z (gateEvents z ++ backEvents z) (following z) ∧
      Here c l v u (ys ++ [y]) (following z) := by
  have r := gatedPC h.answer.1
  rw [if_pos zero] at r
  have path := h.path p
  have last := replay .back _ r (Blocks.keep path p.image) (p.back zero)
  have run : Path c z (gateEvents z ++ backEvents z) (following z) := path.append last
  obtain ⟨row,memory⟩ := h.row.gate
  obtain ⟨next,pos,frame⟩ := row.advance r p.restart
  refine ⟨run,⟨?_,pos,?_,Blocks.keep run p.image,p.next zero,h.invoke.here.target⟩⟩
  · rw [List.length_append,List.length_singleton]
    exact next
  · rw [memory] at frame
    exact done.frame row.table.room frame

theorem Visit.equalLog (h : Visit c l v u ys s xs args body z)
    (g : Visit c l v w ys t xs args body q) (same : stack u = stack w) :
    gateEvents z = gateEvents q ∧ backEvents z = backEvents q := by
  have pc := h.answer.1.trans g.answer.1.symm
  have status := h.answer.2.status.trans g.answer.2.status.symm
  have pos : (gated z).rip = (gated q).rip := by
    rw [gatedPC h.answer.1,gatedPC g.answer.1,status]
  have top : (gated z).regs.get .rsp = (gated q).regs.get .rsp := by
    rw [h.row.gate.1.bindings.sp,g.row.gate.1.bindings.sp,same]
  constructor
  · rw [gateEvents,gateEvents,gate_log z h.row.live,gate_log q g.row.live,pc]
  · exact (same_trace _ _ h.row.gate.1.live g.row.gate.1.live pos top).2

#print axioms Visit.path
#print axioms Visit.advance
#print axioms Visit.equalLog
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
