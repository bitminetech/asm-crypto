import Proofs.Secp256k1Sign.X86MacPath

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.HMACSHA256.X86_64
open Crypto.ChaCha20.X86_64 renaming execute → runOps

set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

private theorem ret_flag (s : Cpu) : (X86.step ⟨.ret,1⟩ s).flags.df = s.flags.df := by
  simp [X86.step,Cpu.stopped,Cpu.readMem,Cpu.setReg]
  split <;> simp_all
  split <;> simp_all [Cpu.halt]

private theorem tail_flag {s t : Cpu} (live : s.ms = none)
    (tail : runRange entry 0x100 8 s = some t) : t.flags.df = s.flags.df := by
  rw [runRange,entry_return_decoded,Option.map_some,Option.some.injEq] at tail
  subst t
  simp only [returnCode,returnSlots,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    X86.run,List.foldl_cons,List.foldl_nil,ret_flag,release_step _ _ _ live]
  simp only [pop_step,restoreSlot,releaseFrame,live,Flags.add,Flags.fromResult]

theorem mac_serial_direction {fast os base auth s input message scope out}
    (h : ProfileEntrySerial fast os base auth s input message 56 200 scope out)
    (forward : s.flags.df = false) : out.flags.df = false := by
  cases h with
  | short _ guard tail _ => exact (tail_flag guard.live tail).trans (guard.df.trans forward)
  | full _ _ _ _ _ _ _ _ _ _ _ finishRun _ _ _ _ tail _ _ _ =>
    obtain ⟨_,_,localSteps,result,_⟩ := finishRun
    exact (tail_flag (s := successState _) result.live tail).trans localSteps.direction

theorem MacPath.direction {fast os base auth j s c events t}
    (h : MacPath fast os base auth j s c events t) : t.flags.df = false := by
  cases h with
  | @run xs o core _ _ =>
    have live := core.result.live
    have df := mac_serial_direction core.serial core.child.direction
    simp only [macEnd,saveTag,runOps,List.foldl_cons,List.foldl_nil]
    simp (config := {decide := true}) [X86.step,Cpu.stopped,live,df,wellFormed2,Operand.isMem,Operand.locked,Op.lockIllegal,Cpu.readOperand,Cpu.writeOperand,
      Crypto.ChaCha20.X86_64.fromReg,Cpu.getReg,Cpu.setReg,Cpu.setRip,Cpu.readMem,Cpu.writeMem]

end Crypto.Secp256k1.Sign.X86_64
