import Proofs.KzgRecoverCellsAndKzgProofs.X86Start

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Crypto.Kzg.BatchImages.X86_64
open private Crypto.Kzg.BatchImages.X86_64.cmp_effect from Proofs.KzgBatchImages.X86Capacity

structure Registers where
  top : Address
  settings : Address
  indices : Address
  cells : Address
  work : Address
  result : Address
  proofs : Address

def bank (s : Cpu) : Registers :=
  ⟨s.regs.get .rsp,s.regs.get .rbx,s.regs.get .rbp,s.regs.get .r12,s.regs.get .r13,s.regs.get .r14,s.regs.get .r15⟩

def initial (l : Layout) (s : Cpu) : Registers :=
  ⟨(stack s).body,l.settings,l.indices.area.base,l.cells.area.base,l.work,l.result,l.proofs⟩

variable {l : Layout} {v : Input} {s : Cpu}

theorem Entry.savedArgs (h : Entry l v s) : bank (started s) = initial l s := by
  obtain ⟨_,_,_,_,key,args⟩ := start_effect .recover s h.live
  simp only [arguments] at args
  have sp := h.start.2.1
  unfold started at sp
  unfold bank initial started
  rw [sp,key,args.2.1,args.2.2.1,args.1,args.2.2.2.1,args.2.2.2.2,h.settings,h.indices,h.cells,h.work,h.result,h.proofs]

theorem guardBank (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 1322#64) = true) :
    bank (execute (guardOps false) s) = bank s := by
  have path : execute (guardOps false) s = step (branch false) (step (compareSize false) (sized s false)) := rfl
  obtain ⟨regs,pc,_,ok⟩ := sized_effect s false live
  rw [path,compareSize,branch,Crypto.Kzg.BatchImages.X86_64.cmp_effect _ _ _ ok,
    step_jcc _ _ (by exact ok) (fun _ => by rw [pc];simp [BitVec.add_assoc]; exact target)]
  split <;> simp (config := {decide := true}) [bank,regs,Regs.get_set_ne]

theorem Entry.guardedArgs (h : Entry l v s) : bank (guarded s) = initial l s :=
  (guardBank (started s) h.start.2.2.2.2.2 (by rw [h.start.1,BitVec.add_assoc];exact h.target)).trans h.savedArgs

#print axioms Entry.savedArgs
#print axioms guardBank
#print axioms Entry.guardedArgs
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance
