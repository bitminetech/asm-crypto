import Proofs.BlsPsi.RISCVContext
import Proofs.BlsFp2Inverse.RISCVWindows

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations DataGrants data_grants_append run_core run_keeps_register)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fragment_replay)
open Crypto.Poly1305.RISCV64 (callerLeave caller_return_slot caller_return_stack caller_return_pc caller_return_memory
  frameSlotAddress savedOffset align_link)
open Crypto.BlsFp2Inverse.RISCV64 (range_read)

def epilogue : List Op := (callerLeave 288).map Op.core

theorem epilogue_checked : Crypto.P256.ModAdd.RISCV64.Linked.checkFragment riscvInstructions 264 epilogue = true := by
  decide +kernel

def restoreOps := epilogue.take 13
def retOps := epilogue.drop 13

theorem leave_parts : epilogue = restoreOps ++ retOps := by decide +kernel

theorem leave_windows :
    sizedPhaseChecked 400 [2] [] restoreOps = true ∧ sizedPhaseChecked 400 [] [] retOps = true := by decide +kernel

private theorem stack_alignment {base : Addr} (c : Invocation base) : (frame c.cpu).base.toNat % 8 = 0 := by
  have ends := Crypto.HMACSHA256.frame_base_end (c.cpu.reg 2) 2048 c.stackAvailable
  have a := c.stackAligned
  change (c.cpu.reg 2-2048#64).toNat + 2048 = (c.cpu.reg 2).toNat at ends
  change (c.cpu.reg 2-2048#64).toNat % 8 = 0
  omega

private theorem exit_stack_base {base : Addr} (c : Invocation base) :
    c.cpu.reg 2-400#64 = (frame c.cpu).base+1648#64 := by
  change c.cpu.reg 2-400#64 = c.cpu.reg 2-2048#64+1648#64
  bv_omega

private theorem leave_grants {base : Addr} {c : Invocation base} {s : CPU}
    (ctx : Context c s) (sp : s.reg 2 = c.cpu.reg 2-400#64) : DataGrants epilogue s := by
  rw [leave_parts,data_grants_append]
  refine ⟨sized_phase_grants ?_ leave_windows.1,sized_phase_grants ⟨by simp,by simp⟩ leave_windows.2⟩
  refine ⟨?_,by simp⟩
  intro r h o aligned fits
  have reg : r = 2 := List.mem_singleton.mp h
  subst r
  rw [sp,exit_stack_base c,BitVec.add_assoc,← show BitVec.ofNat 64 1648 = 1648#64 from rfl,← BitVec.ofNat_add]
  exact ctx.permission _ (range_read (frame_valid c) (stack_alignment c) c.readStack _
    (by omega) (by change 1648 + o + 8 ≤ 2048; omega))

theorem leave_replay {base : Addr} {c : Invocation base} {s : CPU}
    (ctx : Context c s) (pc : s.pc = base+264#64) (sp : s.reg 2 = c.cpu.reg 2-400#64) :
    Replay riscvInstructions base s (observations epilogue s) (runDecoded epilogue s) :=
  fragment_replay epilogue_checked pc (ctx.mapped.loaded .wrapper) (ctx.mapped.grants .wrapper) (leave_grants ctx sp)

def savedAddress (c : CPU) (i : Fin 13) : Addr := c.reg 2-112#64+BitVec.ofNat 64 (8 * i.val)

structure StackWords (original s : CPU) : Prop where
  link : s.mem.read64 (savedAddress original 0) = original.reg 1
  registers : ∀ i : Fin 13, s.mem.read64 (savedAddress original i) = original.reg (frameSlot i.val).register

structure Restored (original s t : CPU) : Prop where
  pc : t.pc = original.reg 1
  sp : t.reg 2 = original.reg 2
  keep : ∀ i : Fin 13, t.reg (frameSlot i.val).register = original.reg (frameSlot i.val).register
  memory : t.mem = s.mem
  status : t.reg 10 = s.reg 10
  platform : t.reg 3 = s.reg 3 ∧ t.reg 4 = s.reg 4

set_option maxRecDepth 14000 in
theorem return_effect (original s : CPU) (sp : s.reg 2 = original.reg 2-400#64)
    (words : StackWords original s) (aligned : (original.reg 1).toNat % 2 = 0) :
    Restored original s (runDecoded epilogue s) := by
  let out := runDecoded epilogue s
  change s.reg 2#5 = original.reg 2 - 400#64 at sp
  have evaluated : out = Crypto.Poly1305.RISCV64.execute (callerLeave 288) s := run_core _ _
  have word (i : Fin 13) :
      Crypto.Poly1305.RISCV64.frameSlotAddress 288 s (frameSlot i.val) = savedAddress original i := by
    unfold Crypto.Poly1305.RISCV64.frameSlotAddress savedOffset savedAddress
    rw [sp,Crypto.HMACSHA256.RISCV64.frameSlot_index i,BitVec.ofNat_add,← BitVec.add_assoc]
    congr 1
    bv_omega
  have pc : out.pc = original.reg 1 := by
    rw [evaluated,caller_return_pc]
    have saved : s.reg 2#5+288#64 = savedAddress original 0 := by
      rw [sp,savedAddress,show BitVec.ofNat 64 (8 * (0 : Fin 13).val) = 0#64 from rfl,BitVec.add_zero]
      bv_omega
    rw [saved,words.link]
    exact align_link _ aligned
  have stack : out.reg 2#5 = original.reg 2#5 := by
    rw [evaluated,caller_return_stack,sp,BitVec.sub_add_cancel]
    rfl
  refine ⟨pc,stack,?_,(congrArg CPU.mem evaluated).trans (caller_return_memory 288 s),?_,
    ?_,?_⟩
  · intro i
    have member : frameSlot i.val ∈ frameSlots := by
      rw [show frameSlots = (List.range 13).map frameSlot by decide +kernel]
      exact List.mem_map.mpr ⟨_,List.mem_range.mpr i.isLt,rfl⟩
    change out.reg (frameSlot i.val).register = _
    rw [evaluated,caller_return_slot _ _ _ member,word]
    exact words.registers i
  · exact run_keeps_register epilogue s 10 (by decide +kernel)
  · exact run_keeps_register epilogue s 3 (by decide +kernel)
  · exact run_keeps_register epilogue s 4 (by decide +kernel)

end Crypto.BlsPsi.RISCV64
