import Proofs.KzgRecoverCellsAndKzgProofs.X86RowArgs

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows

open Blocks (Context Installed Path)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses rangeEvents)

def prepared (s : Cpu) := execute (code .args) s

def launched (c : Context) (s : Cpu) :=
  Calls.entered call c.base (prepared s)

def launchLog (_c : Context) (s : Cpu) :=
  rangeEvents (code .args) s ++ [((prepared s).rip,Calls.call call,Calls.callPush (prepared s))]

structure Body (c : Context) (s : Cpu) : Prop where
  pc : s.rip = c.base + BitVec.ofNat 64 (offset .args)
  image : Installed c s
  live : s.ms = none
  grants : Grants c .args s
  target : canonical (CellRoutine.target call c.base) = true
  push : PermittedAccesses c.auth (prepared s) (Calls.call call) (Calls.callPush (prepared s))

variable {c : Context} {s t : Cpu}

theorem Body.pcAtCall (h : Body c s) :
    (prepared s).rip = c.base + BitVec.ofNat 64 call.1 := by
  rw [prepared,(arguments s h.live).2.2.2.1,h.pc,BitVec.add_assoc]
  rfl

theorem Body.stack (h : Body c s) :
    (prepared s).regs.get .rsp = s.regs.get .rsp :=
  (arguments s h.live).2.2.2.2.1

theorem Body.run (h : Body c s) :
    Path c s (launchLog c s) (launched c s) := by
  have live := (arguments s h.live).2.2.2.2.2.2.1
  have head := replay .args s h.pc h.image h.grants
  have image := Blocks.keep head h.image
  have tail := Placed.call_replay (base := c.base) (prepared s) (member c.adx)
    h.pcAtCall image live h.target h.push
  exact head.append tail

#print axioms Body.pcAtCall
#print axioms Body.run
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
