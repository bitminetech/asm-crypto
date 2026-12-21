import Proofs.KzgVerifyCellKzgProofBatch.X86CombinationPrepare

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord load_word_effect lea_word_effect)
open Crypto.Kzg.Challenge.X86_64 (move_imm_d)
open VerifyBlobKzgProofBatch.X86_64.LinearArgs (store arrange prepared)
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

variable {c : Context} {k : Linear} {s t : Cpu} {v : Input} {l : Layout} {a : Values}

def launch (c : Context) (k : Linear) (s : Cpu) := Calls.entered (call k) c.base (args k s)

def trace (_c : Context) (k : Linear) (s : Cpu) :=
  Native.eventsFor (code k) s ++
    [((args k s).rip,Calls.call (call k),Calls.callPush (args k s))]

def steps (_k : Linear) : Nat := 16

structure Start (c : Context) (k : Linear) (s : Cpu) : Prop where
  pc : s.rip = c.base + BitVec.ofNat 64 (offset k)
  image : Installed c s
  live : s.ms = none
  rights : Grants c k s
  target : canonical (CellRoutine.target (call k) c.base) = true
  push : PermittedAccesses c.auth (args k s) (Calls.call (call k)) (Calls.callPush (args k s))

attribute [local irreducible] args

theorem Start.atCall (h : Start c k s) :
    (args k s).rip = c.base + BitVec.ofNat 64 (call k).1 := by
  rw [(effect k s h.live).2.1,h.pc,BitVec.add_assoc]
  cases k <;> rfl

theorem Start.path (h : Start c k s) : Path c s (trace c k s) (launch c k s) := by
  have live := (effect k s h.live).1.2.2.2.2.2.2.2.trans h.live
  have pre : Path c s (Native.eventsFor (code k) s) (args k s) := by
    unfold args
    exact replay k s h.pc h.image h.rights
  have after := pre.keeps_code c.text h.image
  have step := Placed.call_replay (base := c.base) (args k s) (member c.adx k)
    h.atCall after live h.target h.push
  exact pre.append (Native.lift step)

theorem Start.paired (h : Start c k s) (g : Start c k t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (ptr : word s 80 = word t 80) :
    ∃ log, Path c s log (launch c k s) ∧ Path c t log (launch c k t) ∧ log.length = steps k := by
  have pc := h.pc.trans g.pc.symm
  have eq := same_trace k s t h.live g.live pc sp ptr
  have same : trace c k s = trace c k t := by
    rw [trace,trace,eq,h.atCall,g.atCall,Calls.callPush,Calls.callPush,
      (effect k s h.live).1.1,(effect k t g.live).1.1,sp]
  refine ⟨_,h.path,same.symm ▸ g.path,?_⟩
  cases k <;> rfl

#print axioms Start.atCall
#print axioms Start.path
#print axioms Start.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination
