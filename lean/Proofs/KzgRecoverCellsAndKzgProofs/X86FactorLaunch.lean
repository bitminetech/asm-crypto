import Proofs.KzgRecoverCellsAndKzgProofs.X86FactorArgs

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.FactorCall
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed Path)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

variable {c : Context} {b : Step} {s t : Cpu}

def launch (c : Context) (b : Step) (s : Cpu) := Calls.entered (call c.adx b) c.base (args c b s)

def trace (c : Context) (b : Step) (s : Cpu) :=
  Crypto.Kzg.CellChallenge.X86_64.eventsFor (code c.adx b) s ++
    [((args c b s).rip,Calls.call (call c.adx b),Calls.callPush (args c b s))]

structure Ready (c : Context) (b : Step) (s : Cpu) : Prop where
  pc : s.rip = c.base + BitVec.ofNat 64 (offset b)
  image : Installed c s
  live : s.ms = none
  rights : Grants c b s
  target : canonical (CellRoutine.target (call c.adx b) c.base) = true
  push : PermittedAccesses c.auth (args c b s) (Calls.call (call c.adx b)) (Calls.callPush (args c b s))

attribute [local irreducible] args

theorem Ready.path (h : Ready c b s) : Path c s (trace c b s) (launch c b s) := by
  obtain ⟨keep,mem,pc,_⟩ := setup c b s h.live h.pc
  have live := keep.2.2.2.2.2.2.2.trans h.live
  have initial : Path c s (Crypto.Kzg.CellChallenge.X86_64.eventsFor (code c.adx b) s) (args c b s) := by
    unfold args
    exact replay (c := c) b _ h.pc h.image h.rights
  have after := initial.keeps_code c.text h.image
  have step := Placed.call_replay (base := c.base) (args c b s) (member c.adx b)
    pc after live h.target h.push
  exact initial.append step

theorem Ready.paired (h : Ready c b s) (k : Ready c b t) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ log, Path c s log (launch c b s) ∧ Path c t log (launch c b t) ∧ log.length ≤ 6 := by
  obtain ⟨ks,_,ps,_⟩ := setup c b s h.live h.pc
  obtain ⟨kt,_,pt,_⟩ := setup c b t k.live k.pc
  have same := same_log c b s t h.live k.live (h.pc.trans k.pc.symm) sp
  have eq : trace c b s = trace c b t := by
    rw [trace,trace,same,ps,pt,Calls.callPush,Calls.callPush,ks.1,kt.1,sp]
  refine ⟨_,h.path,eq.symm ▸ k.path,?_⟩
  cases b
  · exact (by decide : 6 ≤ 6)
  · exact (by decide : 6 ≤ 6)
  · exact (by decide : 4 ≤ 6)
  · exact (by decide : 3 ≤ 6)

#print axioms Ready.path
#print axioms Ready.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.FactorCall
