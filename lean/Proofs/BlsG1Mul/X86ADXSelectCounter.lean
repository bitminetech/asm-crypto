import Proofs.BlsG1Mul.X86ADXSelectCore

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (dataEvents localAccesses dataEvents_append DataGrants CodeAuthority data_grants_of_events)
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private abbrev view (s : Cpu) : Regs × Val × Mem × Option MsErr := (s.regs,s.rip,s.mem,s.ms)
def selectCounter : List Instr :=
  [⟨.bin .add .q (.reg .r8) (.imm 8), 4⟩,
   ⟨.bin .cmp .q (.reg .r8) (.imm 144), 7⟩]

theorem select_counter_image : (selectRound.drop 6).take 2 = selectCounter := by
  rw [select_exact]
  rfl

private theorem cursor_next (i : Fin 18) :
    Flags.addResult .q (BitVec.ofNat 64 (i.val * 8)) 8#64 =
      BitVec.ofNat 64 ((i.val + 1) * 8) := by
  revert i
  decide +kernel

private theorem select_branch (i : Fin 18) (flags : Flags) :
    Cc.ne.eval (Flags.sub .q (BitVec.ofNat 64 ((i.val + 1) * 8)) 144#64 flags) =
      decide (i.val + 1 < 18) := by
  have h : ∀ j : Fin 18,
      Value.isZero .q (Flags.subResult .q (BitVec.ofNat 64 ((j.val + 1) * 8)) 144#64) =
        !(decide (j.val + 1 < 18)) := by decide +kernel
  simp [Cc.eval, Flags.sub, Flags.fromResult, h]

private theorem increment_view (s : Cpu) (i : Fin 18) (live : s.ms = none)
    (index : s.regs.get .r8 = BitVec.ofNat 64 (i.val * 8)) :
    view (step ⟨.bin .add .q (.reg .r8) (.imm 8), 4⟩ s) =
      (s.regs.set .r8 (BitVec.ofNat 64 ((i.val + 1) * 8)), s.rip + 4#64, s.mem, none) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, view, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip,
    Value.writeView_q, index, cursor_next]

private theorem compare_view (s : Cpu) (i : Fin 18) (live : s.ms = none)
    (index : s.regs.get .r8 = BitVec.ofNat 64 ((i.val + 1) * 8)) :
    view (step ⟨.bin .cmp .q (.reg .r8) (.imm 144), 7⟩ s) = (s.regs,s.rip + 7#64,s.mem,none) ∧
      Cc.ne.eval (step ⟨.bin .cmp .q (.reg .r8) (.imm 144), 7⟩ s).flags =
        decide (i.val + 1 < 18) := by
  constructor
  · simp [step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.undefBit, Cpu.setRip, view]
  · have flags := select_branch i s.flags
    simpa [step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.undefBit, Cpu.setRip, index, Crypto.HMACSHA256.X86_64.q_trunc] using flags

theorem select_counter_effect (s : Cpu) (i : Fin 18) (live : s.ms = none)
    (index : s.regs.get .r8 = BitVec.ofNat 64 (i.val * 8)) :
    let out := execute selectCounter s
    view out = (s.regs.set .r8 (BitVec.ofNat 64 ((i.val + 1) * 8)),s.rip + 11#64,s.mem,none) ∧
      Cc.ne.eval out.flags = decide (i.val + 1 < 18) := by
  let a := step ⟨.bin .add .q (.reg .r8) (.imm 8), 4⟩ s
  have first := increment_view s i live index
  have updated : a.regs = _ := congrArg Prod.fst first
  have count : a.regs.get .r8 = BitVec.ofNat 64 ((i.val + 1) * 8) := by rw [updated, Regs.get_set_same]
  have after := compare_view a i (congrArg (fun q => q.2.2.2) first) count
  change view (step ⟨.bin .cmp .q (.reg .r8) (.imm 144), 7⟩ a) = _ ∧ _
  refine ⟨?_,after.2⟩
  rw [after.1,updated,show a.rip = _ from congrArg (fun q => q.2.1) first,
    show a.mem = s.mem from congrArg (fun q => q.2.2.1) first,BitVec.add_assoc]
  rfl

structure SelectionStep (s out : Cpu) (i : Fin 18) (bit : Bool) : Prop where
  memory : out.mem = s.mem.writeSize .q (pointAddress s)
    (s.mem.readSize .q (if bit then inputAddress s else pointAddress s))
  cursor : out.regs.get .r8 = BitVec.ofNat 64 ((i.val + 1) * 8)
  mask : out.regs.get .rax = s.regs.get .rax
  stack : out.regs.get .rsp = s.regs.get .rsp
  input : out.regs.get .rbp = s.regs.get .rbp
  pc : out.rip = s.rip + if i.val + 1 < 18 then 0#64 else 43#64
  live : out.ms = none

theorem select_step_effect (s : Cpu) (i : Fin 18) (bit : Bool) (live : s.ms = none)
    (cursor : s.regs.get .r8 = BitVec.ofNat 64 (i.val * 8))
    (mask : s.regs.get .rax = if bit then -1#64 else 0#64)
    (target : canonical s.rip = true) :
    SelectionStep s (execute selectRound s) i bit := by
  let mid := execute selectCore s
  let tail := execute selectCounter mid
  have stage : selectRound = selectCore ++ selectCounter ++ [⟨.jcc .ne (-43#64), 2⟩] := by
    rw [select_exact,selectCore,select_exact,selectCounter]
    rfl
  have core := select_core_frame s live
  have value := select_core_memory s bit live mask
  have midPC : mid.rip = s.rip + 30#64 := core.1
  have midLive : mid.ms = none := core.2.1
  have midCursor : mid.regs.get .r8 = BitVec.ofNat 64 (i.val * 8) := core.2.2.2.2.1.trans cursor
  obtain ⟨finish,control⟩ := select_counter_effect mid i midLive midCursor
  have tailPC : tail.rip = mid.rip + 11#64 := congrArg (fun q => q.2.1) finish
  have tailLive : tail.ms = none := congrArg (fun q => q.2.2.2) finish
  have branchTarget : tail.rip + 2#64 + (-43#64) = s.rip := by rw [tailPC,midPC]; bv_omega
  rw [stage, show execute (selectCore ++ selectCounter ++ [⟨.jcc .ne (-43#64), 2⟩]) s =
      step ⟨.jcc .ne (-43#64), 2⟩ tail from by
    unfold execute tail mid
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,execute]]
  rw [step_jcc _ _ tailLive (by intro _; rwa [branchTarget])]
  have tailRegs : tail.regs = _ := congrArg Prod.fst finish
  refine ⟨?_,?_,?_,?_,?_,?_,tailLive⟩
  · change tail.mem = _
    exact (congrArg (fun q => q.2.2.1) finish).trans value
  · change tail.regs.get .r8 = _
    rw [tailRegs,Regs.get_set_same]
  · change tail.regs.get .rax = _
    rw [tailRegs]
    simpa (config := {decide := true}) [Regs.get_set_ne] using core.2.2.2.2.2
  · change tail.regs.get .rsp = _
    rw [tailRegs]
    simpa (config := {decide := true}) [Regs.get_set_ne] using core.2.2.1
  · change tail.regs.get .rbp = _
    rw [tailRegs]
    simpa (config := {decide := true}) [Regs.get_set_ne] using core.2.2.2.1
  · change (if Cc.ne.eval tail.flags then tail.rip + 2#64 + (-43#64) else tail.rip + 2#64) = _
    rw [control,branchTarget,tailPC,midPC]
    by_cases more : i.val + 1 < 18 <;> simp [more,BitVec.add_assoc]

theorem select_step_events (s : Cpu) (live : s.ms = none) :
    dataEvents selectRound s =
      some [⟨false,pointAddress s,8⟩,⟨false,inputAddress s,8⟩,⟨true,pointAddress s,8⟩] := by
  have stage : selectRound = selectCore ++ (selectCounter ++ [⟨.jcc .ne (-43#64), 2⟩]) := by
    rw [select_exact,selectCore,select_exact,selectCounter]
    rfl
  have one (u : Cpu) : localAccesses u ⟨.bin .add .q (.reg .r8) (.imm 8), 4⟩ = some [] := rfl
  have two (u : Cpu) : localAccesses u ⟨.bin .cmp .q (.reg .r8) (.imm 144), 7⟩ = some [] := rfl
  have three (u : Cpu) : localAccesses u ⟨.jcc .ne (-43#64), 2⟩ = some [] := rfl
  rw [stage,dataEvents_append,select_core_events s live]
  simp only [Option.bind_some,selectCounter,List.cons_append,List.nil_append,dataEvents,
    one,two,three,Option.map_some,List.append_nil,List.nil_append]

theorem select_step_replay {base : Val} {auth : Authority} {s : Cpu} (i : Fin 18) (bit : Bool)
    (pc : s.rip = base + 415#64) (live : s.ms = none)
    (cursor : s.regs.get .r8 = BitVec.ofNat 64 (i.val * 8))
    (mask : s.regs.get .rax = if bit then -1#64 else 0#64)
    (target : canonical s.rip = true)
    (code : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (authority : CodeAuthority instructions base auth)
    (readL : ∀ p, DataByte ⟨false,pointAddress s,8⟩ p → canonical p = true ∧ auth.readable p)
    (readR : ∀ p, DataByte ⟨false,inputAddress s,8⟩ p → canonical p = true ∧ auth.readable p)
    (write : ∀ p, DataByte ⟨true,pointAddress s,8⟩ p → canonical p = true ∧ auth.writable p) :
    Crypto.X86_64.Linked.LinkedReplay (family base) auth s (parentTrace selectRound s)
      (execute selectRound s) ∧ SelectionStep s (execute selectRound s) i bit := by
  have effect := select_step_effect s i bit live cursor mask target
  have data : DataGrants auth selectRound s := by
    apply data_grants_of_events (select_step_events s live)
    intro action found p hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl | rfl | rfl
    · exact readL p hit
    · exact readR p hit
    · exact write p hit
  exact ⟨fragment_replay checked_blocks.2.2.2.1 pc code authority data effect.live,effect⟩

#print axioms select_step_replay

#print axioms select_step_events

#print axioms select_step_effect

#print axioms select_counter_effect
end Crypto.BlsG1Mul.Standard.X86_64.ADX
