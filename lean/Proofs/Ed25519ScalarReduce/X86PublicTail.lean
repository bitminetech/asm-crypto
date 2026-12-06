import Proofs.Ed25519ScalarReduce.X86PublicFragments

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots releaseFrame release_step xor_accumulator)
open Crypto.Kzg.FrMul.X86_64 (restore_observe)
open Crypto.X86_64.LocalReplay (observe observe_append)

theorem final_arguments_public {s t : Cpu} (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    observe finalArgs s = observe finalArgs t := by
  let sa := execute writeOne s
  let sb := execute writeOne t
  have eS := write_one_effect s liveS
  have eT := write_one_effect t liveT
  have rest : observe finalPointers sa = observe finalPointers sb := by
    apply final_pointers_public
    · exact (congrArg Cpu.rip eS).trans ((congrArg (· + 36#64) pc).trans (congrArg Cpu.rip eT).symm)
    · exact (congrArg Cpu.ms eS).trans liveS
    · exact (congrArg Cpu.ms eT).trans liveT
  rw [final_args_split, observe_append, observe_append]
  exact congrArg₂ List.append (write_one_public pc stack liveS liveT) rest

private theorem return_code_public {s t : Cpu} (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    observe (returnCode 136#64 7) s = observe (returnCode 136#64 7) t := by
  let i : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 136), 7⟩
  let a := releaseFrame s 136#64 7
  let b := releaseFrame t 136#64 7
  have start : (step i s).rip = (step i t).rip := by
    rw [show step i s = a from release_step s _ _ liveS, show step i t = b from release_step t _ _ liveT]
    exact congrArg (· + BitVec.ofNat 64 7) pc
  have top : (step i s).regs.get .rsp = (step i t).regs.get .rsp := by
    rw [show step i s = a from release_step s _ _ liveS, show step i t = b from release_step t _ _ liveT]
    simp only [a, b, releaseFrame, Regs.get_set_same, stack]
  have aliveA : (step i s).ms = none := (congrArg Cpu.ms (release_step s _ _ liveS)).trans liveS
  have aliveB : (step i t).ms = none := (congrArg Cpu.ms (release_step t _ _ liveT)).trans liveT
  have traces := restore_observe returnSlots aliveA aliveB start top (by decide +kernel)
  change (s.rip, i, []) :: observe _ (step i s) = (t.rip, i, []) :: observe _ (step i t)
  exact congrArg₂ List.cons (congrArg (fun p : Val => (p, i, ([] : List Crypto.ARM64.Imported.DataAccess))) pc) traces

theorem release_public {s t : Cpu} (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) : observe release s = observe release t := by
  let i : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  have cursor : (step i s).rip = (step i t).rip := by rw [xor_accumulator _ liveS, xor_accumulator _ liveT, pc]
  have sp : (step i s).regs.get .rsp = (step i t).regs.get .rsp := by
    rw [xor_accumulator _ liveS, xor_accumulator _ liveT]
    simp [Cpu.undefBit, Regs.get_set_ne, stack]
  have sa : (step i s).ms = none := by rw [xor_accumulator _ liveS]; exact liveS
  have sb : (step i t).ms = none := by rw [xor_accumulator _ liveT]; exact liveT
  have traces := return_code_public cursor sp sa sb
  change (s.rip, i, []) :: observe _ (step i s) = (t.rip, i, []) :: observe _ (step i t)
  exact congrArg₂ List.cons (congrArg (fun p : Val => (p, i, ([] : List Crypto.ARM64.Imported.DataAccess))) pc) traces

end Crypto.Ed25519.ScalarReduce.X86_64
