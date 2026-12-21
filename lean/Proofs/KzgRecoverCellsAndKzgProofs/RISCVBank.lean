import Proofs.KzgRecoverCellsAndKzgProofs.RISCVStart

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Crypto.Kzg.BatchImages.RISCV64
open Crypto.BlsXmd.RISCV64 (ld br ins lift)
open Crypto.RISCV64 (Instruction)

structure Registers where
  top : Address
  settings : Address
  indices : Address
  cells : Address
  work : Address
  result : Address
  proofs : Address

def bank (s : CPU) : Registers :=
  ⟨s.reg 2,s.reg 9,s.reg 18,s.reg 19,s.reg 20,s.reg 21,s.reg 22⟩

def initial (l : Layout) (s : CPU) : Registers :=
  ⟨(stack s).body,l.settings,l.indices.area.base,l.cells.area.base,l.work,l.result,l.proofs⟩

variable {l : Layout} {v : Input} {s : CPU}

theorem Entry.savedArgs (h : Entry l v s) : bank (started s) = initial l s := by
  obtain ⟨_,_,_,key,args⟩ := start_effect .recover s
  simp only [arguments] at args
  have sp := h.start.2.1
  unfold started at sp
  unfold bank initial started
  rw [sp,key,args.1,args.2.1,args.2.2.1,args.2.2.2.1,args.2.2.2.2,h.settings,h.indices,h.cells,h.work,h.result,h.proofs]

theorem guardBank (s : CPU) :
    bank (execute (ops false) s) = bank s := by
  simp (config := {decide := true}) [bank,ops,guardOps,execute,ld,ins,lift,br,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.reg,CPU.put,CPU.advance]
  all_goals split <;> simp (config := {decide := true})

theorem Entry.guardedArgs (h : Entry l v s) : bank (guarded s) = initial l s :=
  (guardBank (started s)).trans h.savedArgs

#print axioms Entry.savedArgs
#print axioms guardBank
#print axioms Entry.guardedArgs
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance
