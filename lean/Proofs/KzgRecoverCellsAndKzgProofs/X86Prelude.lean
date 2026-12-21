import Proofs.KzgRecoverCellsAndKzgProofs.X86Pending

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (code)
open Crypto.Kzg.BatchImages.X86_64
open BatchResult (required)
open Crypto.Poly1305.X86_64 (loadWord saveWord load_word_effect)
open Crypto.BlsXmd.X86_64 (addRI)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (fromReg)
variable {l : Layout} {v : Input} {s t : Cpu}

theorem advanceTrace (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ptr : s.regs.get .rbp = t.regs.get .rbp) (ls : s.ms = none) (lt : t.ms = none) :
    rangeEvents (code .advance) s = rangeEvents (code .advance) t := by
  simp only [code,rangeEvents]
  rw [addRI _ _ _ _ ls,addRI _ _ _ _ lt,load_word_effect _ _ _ _ _ (by exact ls),
    load_word_effect _ _ _ _ _ (by exact lt)]
  simp (config := {decide := true}) [localAccesses,dataAccesses,operandAccess,loadWord,saveWord,
    fromReg,Ea.addr,Ea.offset,Size.bytes,Regs.get_set_ne,pc,ptr,sp]

def prelude (s : Cpu) := front s ++ rangeEvents (code .advance) (guarded s)

theorem Entry.prelude (h : Entry l v s) (g : Entry l v t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    prelude s = prelude t := by
  have pos : (guarded s).rip = (guarded t).rip := by rw [h.branch.1,g.branch.1,pc]
  have stk : stack s = stack t := by simp only [stack,sp]
  have eq : bank (guarded s) = bank (guarded t) := by rw [h.guardedArgs,g.guardedArgs,initial,initial,stk]
  exact congrArg₂ List.append (h.frontTrace g pc sp)
    (advanceTrace pos (congrArg Registers.top eq) (congrArg Registers.indices eq) h.running g.running)

#print axioms advanceTrace
#print axioms Entry.prelude
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance
