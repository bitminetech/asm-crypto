import Proofs.HKDFSHA256.Code
import Proofs.HKDFSHA256.Reference
import Proofs.HMACSHA256.X86Ranges
import Proofs.HMACSHA256.X86Return

namespace Crypto.HKDFSHA256.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open X86
open Crypto.X86_64 (DataByte Event ScalarForm)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.X86_64 (decodeRange routineAddress direct_call entry
  releaseFrame release_step RangeReady rangeEvents linked_ready_range_executes localBodies fetch_rights
  LinkedExecution LocalInstruction localAccesses PermittedAccesses q_trunc)

def extractEntryCode : List Instr := [
  ⟨.bin .sub .q (.reg .rsp) (.imm 8#64), 4⟩,
  ⟨.call (.rel (-281#64)), 5⟩]

def extractReturnCode : List Instr := [
  ⟨.bin .add .q (.reg .rsp) (.imm 8#64), 4⟩,
  ⟨.ret, 1⟩]

theorem extractEntry_decoded : decodeRange extract 0 2 = some extractEntryCode := by
  decide +kernel

theorem extractReturn_decoded : decodeRange extract 9 2 = some extractReturnCode := by
  decide +kernel

def enterStack (s : Cpu) : Cpu :=
  step ⟨.bin .sub .q (.reg .rsp) (.imm 8#64), 4⟩ s

def extractCallee (base : Val) (s : Cpu) : Cpu :=
  let aligned := enterStack s
  (aligned.push .q (routineAddress base extract + 9#64)).setRip (routineAddress base entry)

def extractReturn (s : Cpu) : Cpu :=
  let ready := releaseFrame s 8#64 4
  { ready with
    regs := ready.regs.set .rsp (ready.regs.get .rsp + 8#64)
    rip := s.mem.readSize .q (s.regs.get .rsp + 8#64) }

theorem enterStack_live (s : Cpu) (live : s.ms = none) : (enterStack s).ms = none := by
  simp [enterStack, step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand,
    Cpu.setRip, Cpu.setReg, Cpu.setFlags, Value.writeView]

theorem enterStack_PC (s : Cpu) (live : s.ms = none) : (enterStack s).rip = s.rip + 4#64 := by
  simp [enterStack, step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand,
    Cpu.setRip, Cpu.setReg, Cpu.setFlags, Value.writeView]

theorem extract_enter (base : Val) (s : Cpu) (pc : s.rip = routineAddress base extract) (live : s.ms = none)
    (target : canonical (routineAddress base entry) = true) :
    X86.run extractEntryCode s = extractCallee base s := by
  have rip : (enterStack s).rip = routineAddress base extract + 4#64 := (enterStack_PC s live).trans (by rw [pc])
  have callTarget : (enterStack s).rip + 5#64 + (-281#64) = routineAddress base entry := by
    have offset : BitVec.ofInt 64 extract.offset + (4#64 + (5#64 + (-281#64))) =
        BitVec.ofInt 64 entry.offset := by decide +kernel
    rw [rip]
    simp only [routineAddress, BitVec.add_assoc, offset]
  change step ⟨.call (.rel (-281#64)), 5⟩ (enterStack s) = _
  rw [direct_call _ _ (enterStack_live s live) (by rw [callTarget]; exact target), callTarget, rip]
  simp only [extractCallee, BitVec.add_assoc]
  rfl

theorem enterStack_rsp (s : Cpu) (live : s.ms = none) :
    (enterStack s).regs.get .rsp = s.regs.get .rsp - 8#64 := by
  simp [enterStack, step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Value.writeView, Regs.get_set_same, Flags.subResult, q_trunc]

theorem enterStack_df (s : Cpu) (live : s.ms = none) : (enterStack s).flags.df = s.flags.df := by
  simp [enterStack, step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Value.writeView, Flags.subResult, Flags.sub, Flags.fromResult]

theorem extract_leave (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 8#64)) = true) :
    X86.run extractReturnCode s = extractReturn s := by
  have release := release_step s 8#64 4 live
  change step ⟨.ret, 1⟩ (step ⟨.bin .add .q (.reg .rsp) (.imm 8#64), 4⟩ s) = _
  rw [release]
  simp [extractReturn, releaseFrame, X86.step, Cpu.stopped, live, Cpu.readMem,
    Cpu.setReg, Value.writeView, Regs.get_set_same, target]

def ExtractTextRights (base : Val) (authority : Authority) : Prop :=
  ∀ i < extract.image.size,
    canonical (routineAddress base extract + BitVec.ofNat 64 i) = true ∧
      authority.executable (routineAddress base extract + BitVec.ofNat 64 i) ∧
      ¬ authority.writable (routineAddress base extract + BitVec.ofNat 64 i)

private theorem extract_local : extract ∈ localBodies := by simp [localBodies]

theorem extract_prefix_fetched (base : Val) (authority : Authority) (s : Cpu)
    (pc : s.rip = routineAddress base extract) (live : s.ms = none) (direction : s.flags.df = false)
    (target : canonical (routineAddress base entry) = true)
    (loaded : extract.Loaded (routineAddress base extract) s.mem.read)
    (text : ExtractTextRights base authority)
    (write : ∀ p, DataByte ⟨true, s.regs.get .rsp - 16#64, 8⟩ p → canonical p = true ∧ authority.writable p) :
    LinkedExecution base authority s (rangeEvents extractEntryCode s) (extractCallee base s) := by
  have decoded0 : Crypto.HMACSHA256.X86_64.decodeAt extract 0 =
      some ⟨.bin .sub .q (.reg .rsp) (.imm 8#64), 4⟩ := by decide +kernel
  have decoded4 : Crypto.HMACSHA256.X86_64.decodeAt extract 4 =
      some ⟨.call (.rel (-281#64)), 5⟩ := by decide +kernel
  have code : ∀ i < extract.image.size,
      canonical (routineAddress base extract + BitVec.ofNat 64 i) = true ∧
        authority.executable (routineAddress base extract + BitVec.ofNat 64 i) :=
    fun i h => ⟨(text i h).1, (text i h).2.1⟩
  have stack : (enterStack s).regs.get .rsp - 8#64 = s.regs.get .rsp - 16#64 := by
    rw [enterStack_rsp s live, BitVec.sub_sub]
    rfl
  have place : (enterStack s).rip = routineAddress base extract + 4#64 := by
    rw [enterStack_PC s live, pc]
  have positioned : RangeReady extract base authority 0 s extractEntryCode := by
    refine ⟨by simpa using pc, by decide, decoded0, by decide, by decide,
      .scalar ⟨ScalarForm.bin .sub .q (.reg .rsp) (.imm 8#64), rfl⟩,
      live, direction, ⟨[], rfl, ?_⟩,
      place, by decide, decoded4, by decide, by decide, .call _ rfl,
      enterStack_live s live, (enterStack_df s live).trans direction, ⟨_, rfl, ?_⟩, trivial⟩
    · refine ⟨?_, fun a seen => (List.not_mem_nil seen).elim⟩
      simpa [pc] using (fetch_rights (off := 0) (len := 4) code (by decide))
    · change PermittedAccesses authority (enterStack s) _
        [⟨true, (enterStack s).regs.get .rsp - 8#64, 8⟩]
      refine ⟨?_, ?_⟩
      · rw [show (enterStack s).rip = _ from place]
        exact fetch_rights (off := 4) (len := 5) code (by decide)
      · intro a member p accessed
        obtain rfl := List.mem_singleton.mp member
        rw [stack] at accessed
        exact write p accessed
  rw [← extract_enter base s pc live target]
  exact linked_ready_range_executes extract base authority 0 s extractEntryCode extract_local loaded
    (fun i h => (text i h).2.2) positioned

theorem extract_suffix_fetched (base : Val) (authority : Authority) (s : Cpu)
    (pc : s.rip = routineAddress base extract + 9#64) (live : s.ms = none) (direction : s.flags.df = false)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 8#64)) = true)
    (loaded : extract.Loaded (routineAddress base extract) s.mem.read)
    (text : ExtractTextRights base authority)
    (read : ∀ p, DataByte ⟨false, s.regs.get .rsp + 8#64, 8⟩ p → canonical p = true ∧ authority.readable p) :
    LinkedExecution base authority s (rangeEvents extractReturnCode s) (extractReturn s) := by
  have decoded9 : Crypto.HMACSHA256.X86_64.decodeAt extract 9 =
      some ⟨.bin .add .q (.reg .rsp) (.imm 8#64), 4⟩ := by decide +kernel
  have decoded13 : Crypto.HMACSHA256.X86_64.decodeAt extract 13 =
      some ⟨.ret, 1⟩ := by decide +kernel
  have code : ∀ i < extract.image.size,
      canonical (routineAddress base extract + BitVec.ofNat 64 i) = true ∧
        authority.executable (routineAddress base extract + BitVec.ofNat 64 i) :=
    fun i h => ⟨(text i h).1, (text i h).2.1⟩
  let ready := releaseFrame s 8#64 4
  have reg : ready.regs.get .rsp = s.regs.get .rsp + 8#64 := by simp [ready, releaseFrame, Regs.get_set_same]
  have atRet : ready.rip = routineAddress base extract + 13#64 := by
    simp [ready, releaseFrame, pc, BitVec.add_assoc]
  have released := release_step s 8#64 4 live
  have positioned : RangeReady extract base authority 9 s extractReturnCode := by
    refine ⟨pc, by decide, decoded9, by decide, by decide,
      .scalar ⟨ScalarForm.bin .add .q (.reg .rsp) (.imm 8#64), rfl⟩,
      live, direction, ⟨[], rfl, ?_⟩, ?_⟩
    · refine ⟨?_, fun a seen => (List.not_mem_nil seen).elim⟩
      rw [pc]
      exact fetch_rights (off := 9) (len := 4) code (by decide)
    · rw [released]
      refine ⟨atRet, by decide, decoded13, by decide, by decide, .scalar ⟨ScalarForm.ret, rfl⟩,
        live, direction, ⟨_, rfl, ?_⟩, trivial⟩
      change PermittedAccesses authority ready _ [⟨false, ready.regs.get .rsp, 8⟩]
      refine ⟨?_, ?_⟩
      · rw [atRet]
        exact fetch_rights (off := 13) (len := 1) code (by decide)
      · intro a member p accessed
        obtain rfl := List.mem_singleton.mp member
        rw [reg] at accessed
        exact read p accessed
  rw [← extract_leave s live target]
  exact linked_ready_range_executes extract base authority 9 s extractReturnCode extract_local loaded
    (fun i h => (text i h).2.2) positioned

end Crypto.HKDFSHA256.X86_64
