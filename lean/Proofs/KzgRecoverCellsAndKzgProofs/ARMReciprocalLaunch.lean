import Proofs.KzgRecoverCellsAndKzgProofs.ARMReciprocalArgs

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Inverting
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {s t : State}

def launch (c : Context) (s : State) := Calls.entered (call) c.base (args c s)

def trace (c : Context) (s : State) :=
  decodedEvents (code) s ++
    Calls.callLog (call) c.base (args c s).sp

structure Ready (c : Context) (s : State) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (offset)
  image : Installed c s
  live : s.status = .Running

attribute [local irreducible] args

theorem Ready.path (h : Ready c s) : Path c s (trace c s) (launch c s) := by
  obtain ⟨keep,mem,pc,_⟩ := setup c s h.pc
  have live := keep.2.2.2.2.2.2.2.2.2.2.2.trans h.live
  have initial : Path c s (decodedEvents (code) s) (args c s) := by
    unfold args
    exact replay (c := c) _ h.pc h.image (by unfold args at live; exact live)
  have after := Blocks.sameImage h.image mem
  have step := Calls.call_replay (base := c.base) (args c s) (member) pc after live
  exact initial.append step

theorem Ready.paired (h : Ready c s) (k : Ready c t) (sp : s.sp = t.sp) :
    ∃ log, Path c s log (launch c s) ∧ Path c t log (launch c t) ∧ log.length ≤ 9 := by
  obtain ⟨ks,_,ps,_⟩ := setup c s h.pc
  obtain ⟨kt,_,pt,_⟩ := setup c t k.pc
  have same := same_log c s t (h.pc.trans k.pc.symm) sp
  have eq : trace c s = trace c t := by
    rw [trace,trace,same,ks.1,kt.1,sp]
  refine ⟨_,h.path,eq.symm ▸ k.path,?_⟩
  exact of_decide_eq_true rfl

#print axioms Ready.path
#print axioms Ready.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Inverting
