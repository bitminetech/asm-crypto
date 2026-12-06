import Proofs.KzgShiftVals.X86ArgumentPath
import Proofs.KzgShiftVals.X86Seed
import Proofs.KzgFrInverse.X86Prefix

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append move)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted push_grants pushInstruction)
open Crypto.Kzg.FrInverse.X86_64 (copyOne copy_one_grants)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.HMACSHA256.X86_64 (saveSlots)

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
  let top := (stackArea c.cpu).base + 88#64
  have stack : c.cpu.regs.get .rsp = top + BitVec.ofNat 64 (8 * saveSlots.length) := by
    change c.cpu.regs.get .rsp = (c.cpu.regs.get .rsp - 136#64) + 88#64 + 48#64
    rw [BitVec.add_assoc]
    exact (BitVec.sub_add_cancel _ _).symm
  have frame := push_grants saveSlots top c.cpu c.live stack (by
    intro off hit
    change DataPermitted c.authority ⟨true, ((stackArea c.cpu).base + 88#64) + BitVec.ofNat 64 off, 8⟩
    rw [BitVec.add_assoc, show 88#64 = BitVec.ofNat 64 88 from rfl, ← BitVec.ofNat_add]
    exact stack_data c true (88 + off) 8 (by change off + 8 ≤ 48 at hit; omega))
  change WrapperGrants c.authority (saveSlots.map pushInstruction ++
    [reserveInstruction, move .rbx .rdi, move .rbp .rsi, move .r12 .rdx]) c.cpu
  rw [wrapper_grants_append]
  exact ⟨pushes_wrapper _ _ frame, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem entry_replay {base : Val} (c : Invocation base) :
    LinkedReplay base c.authority c.cpu (wrapperEvents enter c.cpu) (entered c.cpu) := by
  have precise := enter_effect c.cpu c.live
  have lastLive := (enter_fields c.cpu).live.trans c.live
  have rights : CodeAuthority x86Instructions base c.authority := ⟨c.code.code, c.code.separate⟩
  have native := wrapper_fragment (ops := enter) (off := 0) (by decide +kernel) c.image rights
    (by simpa only [BitVec.add_zero] using c.pc) (precise.symm ▸ lastLive) (entry_grants c)
  exact precise ▸ native

end Crypto.Kzg.ShiftVals.X86_64
