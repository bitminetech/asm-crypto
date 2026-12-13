import Proofs.KzgShiftVals.X86ArgumentPath
import Proofs.KzgShiftVals.X86Seed

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Crypto.Kzg.ShiftVals.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted push_grants pushInstruction)
open Crypto.Kzg.FrInverse.X86_64 (copyOne)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister run_save_registers)

theorem wrapper_grants_append {authority : Authority} (left right : List Instr) (s : Cpu) :
    WrapperGrants authority (left ++ right) s ↔
      WrapperGrants authority left s ∧ WrapperGrants authority right (execute left s) := by
  induction left generalizing s with
  | nil => simp [WrapperGrants, execute]
  | cons instruction tail ih =>
    simp only [List.cons_append, WrapperGrants, ih, execute, List.foldl_cons, and_assoc]

private theorem pushes_wrapper {authority : Authority} (slots : List (GPR × Nat)) (s : Cpu)
    (pushes : Crypto.Poly1305.X86_64.DataGrants authority (slots.map pushInstruction) s) :
    WrapperGrants authority (slots.map pushInstruction) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons h rest ih =>
    rcases h with ⟨r, size⟩
    obtain ⟨⟨data, effect, allowed⟩, restGrants⟩ := pushes
    exact ⟨⟨data, effect, allowed⟩, ih _ restGrants⟩

theorem entry_grants {base : Val} (c : Invocation base) :
    WrapperGrants c.authority enter c.cpu := by
  let top := (stackArea c.cpu).base + 120#64
  have stack : c.cpu.regs.get .rsp = top + BitVec.ofNat 64 (8 * saveSlots.length) := by
    change c.cpu.regs.get .rsp = (c.cpu.regs.get .rsp - 168#64) + 120#64 + 48#64
    rw [BitVec.add_assoc]
    exact (BitVec.sub_add_cancel _ _).symm
  have frame := push_grants saveSlots top c.cpu c.live stack (by
    intro off hit
    change DataPermitted c.authority ⟨true, ((stackArea c.cpu).base + 120#64) + BitVec.ofNat 64 off, 8⟩
    rw [BitVec.add_assoc, show 120#64 = BitVec.ofNat 64 120 from rfl, ← BitVec.ofNat_add]
    exact stack_data c true (120 + off) 8 (by change off + 8 ≤ 48 at hit; omega))
  change WrapperGrants c.authority (saveSlots.map pushInstruction ++
    [reserveInstruction, move .rbx .rdi, loadCount, move .r12 .rdx]) c.cpu
  rw [wrapper_grants_append]
  refine ⟨pushes_wrapper _ _ frame, ?_⟩
  let saved := saveSlots.foldl saveRegister c.cpu
  have saves : execute (saveSlots.map pushInstruction) c.cpu = saved :=
    run_save_registers saveSlots c.cpu c.live
  rw [saves]
  let r := step reserveInstruction saved
  let t := step (move .rbx .rdi) r
  have savedLive : saved.ms = none := c.live
  have rState : r = reservedState c.cpu := by
    change step reserveInstruction saved = _
    rw [reserveInstruction, step_sub_reg_imm _ _ _ savedLive, Value.writeView_q, Value.trunc_q]
    simp [Cpu.getReg, Flags.subResult, reservedState, saved, Value.trunc_q]
  have tPointer : t.regs.get .rsi = c.cpu.regs.get .rsi := by
    change (step (move .rbx .rdi) r).regs.get .rsi = _
    rw [move_effect r .rbx .rdi (rState.symm ▸ c.live), Regs.get_set_ne _ _ _ _ (by decide), rState]
    exact reserved_arg c.cpu .rsi (by decide)
  refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ?_, ⟨[], rfl, by simp⟩, trivial⟩
  refine ⟨[⟨false, t.regs.get .rsi, 8⟩], ?_, ?_⟩
  · simp [loadCount, Crypto.Poly1305.X86_64.localAccesses, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, t, r]
  · intro access hit
    rcases List.mem_singleton.mp hit with rfl
    rw [tPointer]
    have member : countArea c.cpu ∈ fixedRegions base c.cpu := by simp [fixedRegions]
    simpa only [countArea, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      region_data c.authority (countArea c.cpu) (c.fixedValid _ member) false
        (fixed_read c member) 0 8 (by change 0 + 8 ≤ 8; decide)

theorem entry_replay {base : Val} (c : Invocation base) :
    LinkedReplay base c.authority c.cpu (wrapperEvents enter c.cpu) (entered c.cpu) := by
  have precise := enter_effect c.cpu c.live
  have lastLive := (enter_fields c.cpu).live.trans c.live
  have rights : CodeAuthority x86Instructions base c.authority := ⟨c.code.code, c.code.separate⟩
  have native := wrapper_fragment (ops := enter) (off := 0) (by decide +kernel) c.image rights
    (by simpa only [BitVec.add_zero] using c.pc) (precise.symm ▸ lastLive) (entry_grants c)
  exact precise ▸ native

end Crypto.Kzg.ShiftVals.X86_64
