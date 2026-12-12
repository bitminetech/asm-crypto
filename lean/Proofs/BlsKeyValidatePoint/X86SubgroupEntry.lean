import Proofs.BlsKeyValidatePoint.X86Finish

namespace Crypto.BlsKeyValidatePoint.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event read64_write64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (leaWord)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.BlsG1Neg.X86_64 (observations replay_observes)

structure SubgroupEntered (base : Val) (s prior u : Cpu) : Prop where
  pc : u.rip = subgroupBase base
  live : u.ms = none
  stack : u.regs.get .rsp = s.regs.get .rsp - 224#64
  point : u.regs.get .rdi = (pointSlot s).base
  flag : u.regs.get .rsi = (flagSlot s).base
  savedOutput : u.regs.get .rbp = prior.regs.get .rbp
  memory : u.mem = prior.mem.writeSize .q (s.regs.get .rsp - 224#64) (CallSite.subgroup.link base)

def subgroupEntryEvents (base sp : Val) : List Event :=
  [(base + 99#64, leaWord .rdi .rsp 0 4, []),
   (base + 103#64, leaWord .rsi .rsp 144 8, []),
   (base + 111#64, CallSite.subgroup.instruction, [⟨true, sp - 224#64, 8⟩])]

theorem launch_subgroup {adx base rights s t before}
    (res : WrapperResources adx base rights s) (previous : LinkedReplay (family adx base) rights s before t)
    (pc : t.rip = base + 99#64) (live : t.ms = none)
    (sp : t.regs.get .rsp = s.regs.get .rsp - 216#64) :
    ∃ u, LinkedReplay (family adx base) rights t (subgroupEntryEvents base (s.regs.get .rsp)) u ∧
      SubgroupEntered base s t u := by
  let ready := execute subgroupArgs t
  have args := subgroup_args_effect t live
  have grants : DataGrants rights subgroupArgs t := by
    simp [subgroupArgs, leaWord, DataGrants, Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses]
  obtain ⟨_, front⟩ := wrapper_replay (entry_checks adx).2 pc
    (previous.keeps_code ⟨res.code.code, res.code.separate⟩ res.loaded) res.code grants args.live
  have trace : observations subgroupArgs t =
      [(base + 99#64, leaWord .rdi .rsp 0 4, []), (base + 103#64, leaWord .rsi .rsp 144 8, [])] := by
    simp [subgroupArgs, observations, leaWord, Crypto.Poly1305.X86_64.lea_word_effect, live, pc,
      Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, BitVec.add_assoc]
    have effect := Crypto.Poly1305.X86_64.lea_word_effect t .rdi .rsp 0 4 live
    change (step (leaWord .rdi .rsp 0 4) t).rip = _
    rw [effect]
    change t.rip + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have calledAt : ready.rip = base + BitVec.ofNat 64 CallSite.subgroup.offset := by rw [args.pc, pc, BitVec.add_assoc]; rfl
  have first := (replay_observes front).trans trace ▸ wrapper_link front
  have child := call_effect .subgroup calledAt args.live res.subgroup
  have call := call_path .subgroup calledAt args.live
    ((previous.append first).keeps_code ⟨res.code.code, res.code.separate⟩ res.loaded)
    (child_call_access res .subgroup calledAt (args.stack.trans sp))
  have push : ready.regs.get .rsp - 8#64 = s.regs.get .rsp - 224#64 := by rw [args.stack, sp]; bv_omega
  rw [calledAt, push] at call
  refine ⟨_, first.append call, ⟨child.pc, child.live, child.stack.trans push, ?_, ?_, ?_, ?_⟩⟩
  · simp (config := {decide := true}) [child.registers, Regs.get_set_ne, show ready.regs.get .rdi = t.regs.get .rsp from args.point, pointSlot, sp]
  · simp (config := {decide := true}) [child.registers, Regs.get_set_ne, show ready.regs.get .rsi = t.regs.get .rsp + 144#64 from args.flag, flagSlot, sp]
  · simpa (config := {decide := true}) [child.registers, Regs.get_set_ne] using args.outputSaved
  · rw [child.memory, args.memory, push]

theorem subgroup_link {base s prior u} (enter : SubgroupEntered base s prior u) :
    u.mem.readSize .q (u.regs.get .rsp) = CallSite.subgroup.link base := by
  rw [enter.memory, enter.stack, read64_write64]

end Crypto.BlsKeyValidatePoint.X86_64
