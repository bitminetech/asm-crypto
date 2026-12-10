import Proofs.BlsG1Mul.X86ADXMaskCore
import Proofs.P256PointMul.X86Select

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (q_trunc)
open Crypto.Poly1305.X86_64 (dataEvents localAccesses dataEvents_append)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def pointAddress (s : Cpu) := s.regs.get .rsp + s.regs.get .r8 + 144#64
def inputAddress (s : Cpu) := s.regs.get .rbp + s.regs.get .r8
private abbrev view (s : Cpu) : Regs × Val × Mem × Option MsErr := (s.regs, s.rip, s.mem, s.ms)

theorem point_load_view (s : Cpu) (live : s.ms = none) :
    view (step ⟨.mov .q (.reg .rdx) (.mem pointSlot), 8⟩ s) =
      (s.regs.set .rdx (s.mem.readSize .q (pointAddress s)), s.rip + 8#64, s.mem, none) := by
  rw [step_mov_reg_mem .q .rdx _ live rfl]
  simp [view, Cpu.readMem, Cpu.getReg, Ea.addr, Ea.offset, Scale.toVal, pointSlot, pointAddress,
    Value.writeView_q, live, BitVec.add_assoc]

theorem input_load_view (s : Cpu) (live : s.ms = none) :
    view (step ⟨.mov .q (.reg .rcx) (.mem inputSlot), 5⟩ s) =
      (s.regs.set .rcx (s.mem.readSize .q (inputAddress s)), s.rip + 5#64, s.mem, none) := by
  rw [step_mov_reg_mem .q .rcx _ live rfl]
  simp [view, Cpu.readMem, Cpu.getReg, Ea.addr, Ea.offset, Scale.toVal, inputSlot, inputAddress,
    Value.writeView_q, live, BitVec.add_assoc]

theorem point_store_view (s : Cpu) (live : s.ms = none) :
    view (step ⟨.mov .q (.mem pointSlot) (.reg .rdx), 8⟩ s) =
      (s.regs, s.rip + 8#64, s.mem.writeSize .q (pointAddress s) (s.regs.get .rdx), none) := by
  simp [view, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Operand.locked, Op.lockIllegal,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset,
    Scale.toVal, q_trunc, pointSlot, pointAddress, BitVec.add_assoc]

def selectCore : List Instr := selectRound.take 6

theorem select_core_image :
    selectCore = [⟨.mov .q (.reg .rdx) (.mem pointSlot), 8⟩,
      ⟨.mov .q (.reg .rcx) (.mem inputSlot), 5⟩] ++ maskCore ++
      [⟨.mov .q (.mem pointSlot) (.reg .rdx), 8⟩] := by
  rw [selectCore, select_exact]
  rfl

theorem select_core_memory (s : Cpu) (bit : Bool) (live : s.ms = none)
    (mask : s.regs.get .rax = if bit then -1#64 else 0#64) :
    (execute selectCore s).mem =
      s.mem.writeSize .q (pointAddress s)
        (s.mem.readSize .q (if bit then inputAddress s else pointAddress s)) := by
  let first := step ⟨.mov .q (.reg .rdx) (.mem pointSlot), 8⟩ s
  let second := step ⟨.mov .q (.reg .rcx) (.mem inputSlot), 5⟩ first
  let third := execute maskCore second
  have a := point_load_view s live
  have ar : first.regs = _ := congrArg Prod.fst a
  have b := input_load_view first (congrArg (fun q => q.2.2.2) a)
  have br : second.regs = (s.regs.set .rdx (s.mem.readSize .q (pointAddress s))).set .rcx
      (s.mem.readSize .q (inputAddress s)) := by
    change (view second).1 = _
    rw [b]
    simp (config := {decide := true}) [ar, show first.mem = s.mem from congrArg (fun q => q.2.2.1) a,
      inputAddress, Regs.get_set_ne]
  have bm : second.mem = s.mem := by
    exact (congrArg (fun q => q.2.2.1) b).trans (congrArg (fun q => q.2.2.1) a)
  have bmLive : second.ms = none := congrArg (fun q => q.2.2.2) b
  have bmMask : second.regs.get .rax = if bit then -1#64 else 0#64 := by
    rw [br]
    simpa (config := {decide := true}) [Regs.get_set_ne] using mask
  have c := mask_core_effect second bmLive
  have cm : third.mem = s.mem := (congrArg (fun q => q.2.2.1) c).trans bm
  have cr : third.regs = _ := congrArg Prod.fst c
  have cl : third.ms = none := congrArg (fun q => q.2.2.2) c
  have cv := mask_core_selected second bit bmLive bmMask
  have value : third.regs.get .rdx = s.mem.readSize .q
      (if bit then inputAddress s else pointAddress s) := by
    rw [cv, br]
    simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same]
    split <;> rfl
  have addr : pointAddress third = pointAddress s := by
    unfold pointAddress
    rw [cr, br]
    simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same]
  rw [select_core_image]
  change (step ⟨.mov .q (.mem pointSlot) (.reg .rdx), 8⟩ third).mem = _
  have d := point_store_view third cl
  exact (congrArg (fun q => q.2.2.1) d).trans (by rw [cm, addr, value])

theorem select_core_frame (s : Cpu) (live : s.ms = none) :
    let out := execute selectCore s
    out.rip = s.rip + 30#64 ∧ out.ms = none ∧
    out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rbp = s.regs.get .rbp ∧
    out.regs.get .r8 = s.regs.get .r8 ∧ out.regs.get .rax = s.regs.get .rax := by
  let first := step ⟨.mov .q (.reg .rdx) (.mem pointSlot), 8⟩ s
  let second := step ⟨.mov .q (.reg .rcx) (.mem inputSlot), 5⟩ first
  let third := execute maskCore second
  have a := point_load_view s live
  have b := input_load_view first (congrArg (fun q => q.2.2.2) a)
  have c := mask_core_effect second (congrArg (fun q => q.2.2.2) b)
  have d := point_store_view third (congrArg (fun q => q.2.2.2) c)
  have ar : first.regs = _ := congrArg Prod.fst a
  have br : second.regs = _ := congrArg Prod.fst b
  have cr : third.regs = _ := congrArg Prod.fst c
  have dr : (step ⟨.mov .q (.mem pointSlot) (.reg .rdx), 8⟩ third).regs = third.regs :=
    congrArg Prod.fst d
  rw [select_core_image]
  change (step ⟨.mov .q (.mem pointSlot) (.reg .rdx), 8⟩ third).rip = _ ∧ _
  refine ⟨?_, congrArg (fun q => q.2.2.2) d, ?_, ?_, ?_, ?_⟩
  · rw [show (step ⟨.mov .q (.mem pointSlot) (.reg .rdx), 8⟩ third).rip = third.rip + 8#64 from
      congrArg (fun q => q.2.1) d,
      show third.rip = second.rip + 9#64 from congrArg (fun q => q.2.1) c,
      show second.rip = first.rip + 5#64 from congrArg (fun q => q.2.1) b,
      show first.rip = s.rip + 8#64 from congrArg (fun q => q.2.1) a]
    bv_omega
  all_goals
    change (step ⟨.mov .q (.mem pointSlot) (.reg .rdx), 8⟩ third).regs.get _ = _
    rw [dr, cr, br, ar]
    simp (config := {decide := true}) [Regs.get_set_ne]

#print axioms select_core_frame

theorem select_core_events (s : Cpu) (live : s.ms = none) :
    dataEvents selectCore s = some
      [⟨false, pointAddress s, 8⟩, ⟨false, inputAddress s, 8⟩, ⟨true, pointAddress s, 8⟩] := by
  let first := step ⟨.mov .q (.reg .rdx) (.mem pointSlot), 8⟩ s
  let second := step ⟨.mov .q (.reg .rcx) (.mem inputSlot), 5⟩ first
  let third := execute maskCore second
  have a := point_load_view s live
  have b := input_load_view first (congrArg (fun q => q.2.2.2) a)
  have c := mask_core_effect second (congrArg (fun q => q.2.2.2) b)
  have ar : first.regs = _ := congrArg Prod.fst a
  have br : second.regs = _ := congrArg Prod.fst b
  have cr : third.regs = _ := congrArg Prod.fst c
  have left : localAccesses s ⟨.mov .q (.reg .rdx) (.mem pointSlot), 8⟩ =
      some [⟨false, pointAddress s, 8⟩] := by
    change some [(⟨false, pointSlot.addr s (s.rip + 8#64), 8⟩ : Crypto.ARM64.Imported.DataAccess)] = _
    simp [Ea.addr, Ea.offset, pointSlot, pointAddress, Scale.toVal, BitVec.add_assoc]
  have right : localAccesses first ⟨.mov .q (.reg .rcx) (.mem inputSlot), 5⟩ =
      some [⟨false, inputAddress s, 8⟩] := by
    change some [(⟨false, inputSlot.addr first (first.rip + 5#64), 8⟩ : Crypto.ARM64.Imported.DataAccess)] = _
    simp (config := {decide := true}) [Ea.addr, Ea.offset, inputSlot, inputAddress,
      Scale.toVal, ar, Regs.get_set_ne]
  have writes : localAccesses third ⟨.mov .q (.mem pointSlot) (.reg .rdx), 8⟩ =
      some [⟨true, pointAddress s, 8⟩] := by
    change some [(⟨true, pointSlot.addr third (third.rip + 8#64), 8⟩ : Crypto.ARM64.Imported.DataAccess)] = _
    simp (config := {decide := true}) [Ea.addr, Ea.offset, pointSlot, pointAddress, Scale.toVal,
      cr, br, ar, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]
  rw [select_core_image]
  simp only [List.cons_append, List.nil_append, dataEvents, left, right, Option.bind_some, Option.map_some]
  simp only [show step ⟨.mov .q (.reg .rdx) (.mem pointSlot), 8⟩ s = first from rfl,
    right, Option.bind_some, Option.map_some, Option.map_map]
  change (dataEvents (maskCore ++ [⟨.mov .q (.mem pointSlot) (.reg .rdx), 8⟩]) second).map
      (fun e => [⟨false, pointAddress s, 8⟩, ⟨false, inputAddress s, 8⟩] ++ e) = _
  rw [dataEvents_append]
  have e1 (u : Cpu) : localAccesses u ⟨.bin .xor .q (.reg .rcx) (.reg .rdx), 3⟩ = some [] := rfl
  have e2 (u : Cpu) : localAccesses u ⟨.bin .and .q (.reg .rcx) (.reg .rax), 3⟩ = some [] := rfl
  have e3 (u : Cpu) : localAccesses u ⟨.bin .xor .q (.reg .rdx) (.reg .rcx), 3⟩ = some [] := rfl
  have empty : dataEvents maskCore second = some [] := by
    simp only [dataEvents, maskCore, e1, e2, e3, Option.bind_some, Option.map_some, List.nil_append]
  rw [empty]
  simp only [Option.bind_some, Option.map_some, List.nil_append]
  change (dataEvents [⟨.mov .q (.mem pointSlot) (.reg .rdx), 8⟩] third).map _ = _
  simp only [dataEvents, writes, Option.bind_some, Option.map_some]
  rfl

theorem select_core_public (s t : Cpu) (liveS : s.ms = none) (liveT : t.ms = none)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (input : s.regs.get .rbp = t.regs.get .rbp)
    (offset : s.regs.get .r8 = t.regs.get .r8) :
    dataEvents selectCore s = dataEvents selectCore t := by
  rw [select_core_events s liveS, select_core_events t liveT]
  simp only [pointAddress, inputAddress, stack, input, offset]

#print axioms select_core_public

#print axioms select_core_events

#print axioms select_core_memory

#print axioms point_load_view
#print axioms input_load_view
#print axioms point_store_view
end Crypto.BlsG1Mul.Standard.X86_64.ADX
