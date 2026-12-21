import Proofs.KzgVerifyCellKzgProofBatch.X86RowArgs

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows

open Blocks (Context Installed)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

def prepared (r : Rows) (s : Cpu) := execute (args r) s

def launched (c : Context) (r : Rows) (s : Cpu) :=
  Calls.entered (call r) c.base (prepared r s)

def launchLog (_c : Context) (r : Rows) (s : Cpu) :=
  Native.eventsFor (args r) s ++ [((prepared r s).rip,Calls.call (call r),Calls.callPush (prepared r s))]

structure Body (c : Context) (r : Rows) (s : Cpu) : Prop where
  pc : s.rip = c.base + BitVec.ofNat 64 (bodyStart r)
  image : Installed c s
  live : s.ms = none
  grants : Grants c r .args s
  target : canonical (CellRoutine.target (call r) c.base) = true
  push : PermittedAccesses c.auth (prepared r s) (Calls.call (call r)) (Calls.callPush (prepared r s))

variable {c : Context} {r : Rows} {s t : Cpu}

theorem Body.pcAtCall (h : Body c r s) :
    (prepared r s).rip = c.base + BitVec.ofNat 64 (call r).1 := by
  rw [prepared,(arguments r s h.live).2.2.2.1,h.pc,BitVec.add_assoc]
  cases r <;> rfl

theorem Body.stack (h : Body c r s) :
    (prepared r s).regs.get .rsp = s.regs.get .rsp :=
  (arguments r s h.live).2.2.2.2.1

theorem Body.run (h : Body c r s) :
    Path c s (launchLog c r s) (launched c r s) := by
  have live := (arguments r s h.live).2.2.2.2.2.2
  have head := replay r .args s h.pc h.image h.grants
  have image := head.keeps_code c.text h.image
  have tail := Placed.call_replay (base := c.base) (prepared r s) (member c.adx r)
    h.pcAtCall image live h.target h.push
  exact head.append (Native.lift tail)

#print axioms Body.pcAtCall
#print axioms Body.run
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows
