import Proofs.KzgRecoverCellsAndKzgProofs.X86Launch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open X86
open Crypto.Kzg.BatchImages.X86_64 (record rd)
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (move move_effect loadWord load_word_effect)
open Crypto.BlsXmd.X86_64 (addRR)

variable {l : Layout} {v : Input} {s t : Cpu}

private theorem offsets (s : Cpu) (live : s.ms = none) :
    rangeEvents (code .pointers) s = record s.rip (code .pointers)
      [[rd (s.regs.get .rbp + 8)],[],[rd (s.regs.get .r12 + 8)],[],[],[]] := by
  simp (config := {decide := true}) [code,pointer,record,rangeEvents,load_word_effect,addRR,
    move_effect,live,Regs.get_set_ne,rd,BitVec.add_assoc]
  simp (config := {decide := true}) [localAccesses,dataAccesses,operandAccess,move,loadWord,
    fromReg,Ea.addr,Ea.offset,Size.bytes,Regs.get_set_ne]

attribute [local irreducible] screened

theorem Launch.log {c : Context} (d : Launch c l v s) (e : Launch c l v t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) : pointerLog s = pointerLog t := by
  have pos := d.screen.2.trans e.screen.2.symm
  have stk : stack s = stack t := by simp only [stack,sp]
  have eq : bank (screened s) = bank (screened t) := by
    rw [d.args.1,e.args.1,workArgs,workArgs,initial,initial,stk]
  have i : (screened s).regs.get .rbp = (screened t).regs.get .rbp := congrArg Registers.indices eq
  have j : (screened s).regs.get .r12 = (screened t).regs.get .r12 := congrArg Registers.cells eq
  rw [pointerLog,pointerLog,offsets _ d.args.2.1,offsets _ e.args.2.1,pos,i,j]

#print axioms Launch.log
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
