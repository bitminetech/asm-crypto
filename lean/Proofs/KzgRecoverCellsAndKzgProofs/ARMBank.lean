import Proofs.KzgRecoverCellsAndKzgProofs.ARMStart

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.BatchImages.ARM64
open Crypto.ChaCha20.ARM64 (execute)

structure Registers where
  top : Address
  settings : Address
  indices : Address
  cells : Address
  work : Address
  result : Address
  proofs : Address

def bank (s : State) : Registers :=
  ⟨s.sp,s.readReg64 .x19,s.readReg64 .x20,s.readReg64 .x21,s.readReg64 .x22,s.readReg64 .x23,s.readReg64 .x24⟩

def initial (l : Layout) (s : State) : Registers :=
  ⟨(stack s).body,l.settings,l.indices.area.base,l.cells.area.base,l.work,l.result,l.proofs⟩

variable {l : Layout} {v : Input} {s : State}

theorem Entry.savedArgs (h : Entry l v s) : bank (started s) = initial l s := by
  obtain ⟨_,_,_,_,key,res,out,args⟩ := start_effect .recover s h.frame.align h.frame.aligned h.frame.write h.frame.list
  simp only [arguments] at args
  have sp := h.start.2.1
  unfold started at sp
  unfold bank initial started
  rw [sp,key,args.1,args.2.1,args.2.2,res,out,h.settings,h.indices,h.cells,h.work,h.result,h.proofs]

theorem guardBank (s : State) (read : s.mem.canRead (s.readReg64 .x22) 8 = true) :
    bank (runDecoded (guardOps false) s) = bank s := by
  let u := execute amount (execute (scale false) s)
  have grant : u.mem.canRead (u.readReg64 .x22) 8 = true := by
    unfold u
    rw [amount_effect,scaled]
    exact read
  change bank (execute (capacityBranch 1036) (execute compareSize (execute (loadSize false) u))) = _
  rw [capacity_effect,load_size _ _ grant]
  unfold u
  rw [amount_effect,scaled]
  rfl

theorem Entry.guardedArgs (h : Entry l v s) : bank (guarded s) = initial l s :=
  (guardBank (started s) h.start.2.2.2.2.2).trans h.savedArgs

#print axioms Entry.savedArgs
#print axioms guardBank
#print axioms Entry.guardedArgs
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance
