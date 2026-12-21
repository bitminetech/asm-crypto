import Proofs.KzgRecoverCellsAndKzgProofs.ARMFactorArgs

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.FactorCall
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {b : Step} {s t : State}

def launch (c : Context) (b : Step) (s : State) := Calls.entered (call b) c.base (args c b s)

def trace (c : Context) (b : Step) (s : State) :=
  decodedEvents (code b) s ++
    Calls.callLog (call b) c.base (args c b s).sp

structure Ready (c : Context) (b : Step) (s : State) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (offset b)
  image : Installed c s
  live : s.status = .Running

attribute [local irreducible] args

theorem Ready.path (h : Ready c b s) : Path c s (trace c b s) (launch c b s) := by
  obtain ⟨keep,mem,pc,_⟩ := setup c b s h.pc
  have live := keep.2.2.2.2.2.2.2.2.2.2.2.trans h.live
  have initial : Path c s (decodedEvents (code b) s) (args c b s) := by
    unfold args
    exact replay (c := c) b _ h.pc h.image (by unfold args at live; exact live)
  have after := Blocks.sameImage h.image mem
  have step := Calls.call_replay (base := c.base) (args c b s) (member b) pc after live
  exact initial.append step

theorem Ready.paired (h : Ready c b s) (k : Ready c b t) (sp : s.sp = t.sp) :
    ∃ log, Path c s log (launch c b s) ∧ Path c t log (launch c b t) ∧ log.length ≤ 5 := by
  obtain ⟨ks,_,ps,_⟩ := setup c b s h.pc
  obtain ⟨kt,_,pt,_⟩ := setup c b t k.pc
  have same := same_log c b s t (h.pc.trans k.pc.symm) sp
  have eq : trace c b s = trace c b t := by
    rw [trace,trace,same,ks.1,kt.1,sp]
  refine ⟨_,h.path,eq.symm ▸ k.path,?_⟩
  cases b
  · exact (by decide : 5 ≤ 5)
  · exact (by decide : 5 ≤ 5)
  · exact (by decide : 5 ≤ 5)
  · exact (by decide : 4 ≤ 5)

#print axioms Ready.path
#print axioms Ready.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.FactorCall
