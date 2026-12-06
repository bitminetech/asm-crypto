import Proofs.Ed25519ScalarReduce.X86FinalRun
import Proofs.HMACSHA256.X86KeySetup

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2350000

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset returnCode returnSlots popInstruction
  xor_accumulator restoredState return_run restored_register restored_stack_and_link restored_live
  restored_status releaseFrame release_step)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted DataGrants restore_grants)
open Crypto.P256.ModAdd (Words)
open Crypto.X86_64 (Event savedReg)

def afterReturn (base : Val) (s : Cpu) := execute release (afterFinal base s)

private def clearStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def beforeReturn (s : Cpu) := step clearStatus s

private theorem before_return_fields (s : Cpu) (live : s.ms = none) :
    (beforeReturn s).mem = s.mem ∧ (beforeReturn s).regs.get .rsp = s.regs.get .rsp ∧
      (beforeReturn s).regs.get .rax = 0 ∧ (beforeReturn s).ms = none := by
  unfold beforeReturn clearStatus
  rw [xor_accumulator s live]
  simp (config := {decide := true}) [Cpu.undefBit, Regs.get_set_same, Regs.get_set_ne, live]

private theorem return_offset (s : Cpu) :
    (snapshotRegion s).base + 136#64 = (scratchRegion s).base + 192#64 := by
  change s.regs.get .rsp - 184#64 + 136#64 = s.regs.get .rsp - 240#64 + 192#64
  bv_omega

private theorem link_offset (s : Cpu) : (scratchRegion s).base + 240#64 = (linkRegion s).base :=
  BitVec.sub_add_cancel _ _

private theorem Invocation.return_read {base : Val} (call : Invocation base) (off : Nat)
    (start : 192 ≤ off) (aligned : off % 8 = 0) (fits : off + 8 ≤ 248) :
    DataPermitted call.authority ⟨false, (scratchRegion call.cpu).base + BitVec.ofNat 64 off, 8⟩ := by
  rintro p ⟨j, limit, rfl⟩
  change j < 8 at limit
  have addr : (scratchRegion call.cpu).base + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
      (scratchRegion call.cpu).base + BitVec.ofNat 64 (off + j) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  change canonical _ = true ∧ call.authority.readable _
  rw [addr]
  by_cases link : off = 240
  · subst off
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, link_offset]
    exact call.link.read _ (caller_region_contains_offset _ call.link.extent j limit)
  · have lower : off + j < 240 := by omega
    exact call.scratch.read _ (caller_region_contains_offset _ call.scratch.extent (off + j) lower)

theorem Invocation.return_grants {base : Val} (call : Invocation base) (s : Cpu)
    (live : s.ms = none) (stack : s.regs.get .rsp = (snapshotRegion call.cpu).base) :
    DataGrants call.authority release s := by
  let r := beforeReturn s
  have view := before_return_fields s live
  have atSave : (releaseFrame r 136#64 7).regs.get .rsp =
      (scratchRegion call.cpu).base + BitVec.ofNat 64 192 := by
    rw [releaseFrame, Regs.get_set_same, view.2.1, stack]
    exact return_offset call.cpu
  unfold release returnCode
  refine ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ?_⟩⟩
  change DataGrants call.authority (returnSlots.map popInstruction ++ [returnInstr])
    (step ⟨.bin .add .q (.reg .rsp) (.imm 136#64), 7⟩ r)
  rw [release_step _ _ _ view.2.2.2]
  exact restore_grants returnSlots (scratchRegion call.cpu).base 192 _ view.2.2.2 atSave
    (by decide) (by decide) (fun i lo align hi => call.return_read i lo align hi)

private theorem Invocation.original_link {base : Val} (call : Invocation base) {out : Cpu} {events}
    (path : LinkedRun base call.authority call.cpu events out) :
    out.mem.readSize .q (call.cpu.regs.get .rsp) = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp) := by
  apply Mem.readN_congr
  intro j bound
  change j < 8 at bound
  have inside := caller_region_contains_offset _ call.link.extent j bound
  apply path.keeps_unwritable
  intro allowed
  rcases call.permissions.write _ allowed with stack | output
  · exact call.scratchLink _ ⟨stack, inside⟩
  · exact call.outputLink _ ⟨output, inside⟩

structure Returned {base : Val} (call : Invocation base) (events : List Event) (answer : Words) : Prop where
  path : LinkedRun base call.authority call.cpu events (afterReturn base call.cpu)
  memory : (afterReturn base call.cpu).mem = (afterFinal base call.cpu).mem
  rsp : (afterReturn base call.cpu).regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  link : (afterReturn base call.cpu).rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp)
  saved : ∀ i : Fin 6, (afterReturn base call.cpu).regs.get (savedReg i) =
    (afterFinal base call.cpu).mem.readSize .q (savedBase call.cpu + BitVec.ofNat 64 (savedOffset i))
  status : (afterReturn base call.cpu).regs.get .rax = 0
  live : (afterReturn base call.cpu).ms = none

private theorem return_effect (s : Cpu) (live : (beforeReturn s).ms = none)
    (target : canonical ((beforeReturn s).mem.readSize .q ((beforeReturn s).regs.get .rsp + 136#64 + 48#64)) = true) :
    execute release s = restoredState (beforeReturn s) 136#64 7 := by
  change X86.run (returnCode 136#64 7) (beforeReturn s) = _
  exact return_run (beforeReturn s) 136#64 7 live target

attribute [local irreducible] afterFinal

theorem FinalRun.return_run {base : Val} {call : Invocation base} {events answer} (run : FinalRun call events answer) :
    ∃ tail, Returned call (events ++ tail) answer := by
  let s := afterFinal base call.cpu
  let r := beforeReturn s
  have view := before_return_fields s run.live
  have sp : r.regs.get .rsp = (snapshotRegion call.cpu).base := view.2.1.trans run.stack
  have saved : r.regs.get .rsp + 136#64 = savedBase call.cpu := by
    rw [sp]
    change call.cpu.regs.get .rsp - 184#64 + 136#64 = call.cpu.regs.get .rsp - 48#64
    bv_omega
  have link : r.regs.get .rsp + 136#64 + 48#64 = call.cpu.regs.get .rsp := by
    rw [saved]
    exact BitVec.sub_add_cancel _ _
  have target : canonical (r.mem.readSize .q (r.regs.get .rsp + 136#64 + 48#64)) = true := by
    rw [link, view.1, call.original_link run.path]
    exact call.returnCanonical
  have actual : afterReturn base call.cpu = restoredState r 136#64 7 :=
    return_effect s view.2.2.2 target
  have frame := restored_stack_and_link r 136#64 7
  have awake : (afterReturn base call.cpu).ms = none := by
    rw [actual, restored_live]
    exact view.2.2.2
  have fetched := run.path.keeps_code (call.code_rights .entry) (call.code .entry)
  have pc : s.rip = base + BitVec.ofNat 64 215 := run.pc
  obtain ⟨tail, replay, _⟩ := call.entry_fragment entry_sites.2.2.2.2 pc fetched (call.return_grants s run.live run.stack) awake
  refine ⟨tail, ⟨run.path.append replay, ?_, ?_, ?_, ?_, ?_, awake⟩⟩
  · exact (congrArg Cpu.mem actual).trans (frame.2.2.trans view.1)
  · rw [actual, frame.1, show 56#64 = 48#64 + 8#64 by rfl, ← BitVec.add_assoc, link]
  · rw [actual, frame.2.1, link, view.1]
    exact call.original_link run.path
  · intro i
    rw [actual, restored_register, saved, view.1]
    rfl
  · rw [actual, restored_status]
    exact view.2.2.1

end Crypto.Ed25519.ScalarReduce.X86_64
