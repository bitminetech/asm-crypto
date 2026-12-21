import Proofs.KzgRecoverCellsAndKzgProofs.X86ReciprocalArgs

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Inverting
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed Path)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

variable {c : Context} {s t : Cpu}

def launch (c : Context) (s : Cpu) := Calls.entered (call c.adx) c.base (args c s)

def trace (c : Context) (s : Cpu) :=
  Crypto.Kzg.CellChallenge.X86_64.eventsFor (code c.adx) s ++
    [((args c s).rip,Calls.call (call c.adx),Calls.callPush (args c s))]

structure Ready (c : Context) (s : Cpu) : Prop where
  pc : s.rip = c.base + BitVec.ofNat 64 (offset)
  image : Installed c s
  live : s.ms = none
  rights : Grants c s
  target : canonical (CellRoutine.target (call c.adx) c.base) = true
  push : PermittedAccesses c.auth (args c s) (Calls.call (call c.adx)) (Calls.callPush (args c s))

attribute [local irreducible] args

theorem Ready.path (h : Ready c s) : Path c s (trace c s) (launch c s) := by
  obtain ⟨keep,mem,pc,_⟩ := setup c s h.live h.pc
  have live := keep.2.2.2.2.2.2.2.trans h.live
  have initial : Path c s (Crypto.Kzg.CellChallenge.X86_64.eventsFor (code c.adx) s) (args c s) := by
    unfold args
    exact replay (c := c) _ h.pc h.image h.rights
  have after := initial.keeps_code c.text h.image
  have step := Placed.call_replay (base := c.base) (args c s) (member c.adx)
    pc after live h.target h.push
  exact initial.append step

theorem Ready.paired (h : Ready c s) (k : Ready c t) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ log, Path c s log (launch c s) ∧ Path c t log (launch c t) ∧ log.length ≤ 9 := by
  obtain ⟨ks,_,ps,_⟩ := setup c s h.live h.pc
  obtain ⟨kt,_,pt,_⟩ := setup c t k.live k.pc
  have same := same_log c s t h.live k.live (h.pc.trans k.pc.symm)
  have eq : trace c s = trace c t := by
    rw [trace,trace,same,ps,pt,Calls.callPush,Calls.callPush,ks.1,kt.1,sp]
  refine ⟨_,h.path,eq.symm ▸ k.path,?_⟩
  exact of_decide_eq_true rfl

#print axioms Ready.path
#print axioms Ready.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Inverting
