import Proofs.Secp256k1ModPow.X86LoopReplay
import Proofs.Secp256k1ModPow.X86Result
import Proofs.Secp256k1ModPow.X86CopyAccess

namespace Crypto.Secp256k1.ModPow.X86_64

open Crypto.Ed25519.ScalarMul.X86_64 (returnCode successFrame)
open X86
open Crypto.Baseline (Authority)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted pushInstruction restore_grants)
open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots popInstruction)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append execute_append)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X25519.Mul.X86_64 (publicEvents)

theorem push_shape : Crypto.P256.ModMul.X86_64.pushCode = saveSlots.map pushInstruction := by decide +kernel
theorem restore_shape : Crypto.P256.ModMul.X86_64.restore = returnSlots.map popInstruction ++ [returnInstr] := by
  decide +kernel

private theorem push_data {a : Authority} (slots : List (GPR × Nat)) (s : Cpu)
    (grants : Crypto.Kzg.FrMul.X86_64.DataGrants a (slots.map pushInstruction) s) :
    DataGrants a (slots.map pushInstruction) s := by
  induction slots generalizing s with
  | nil => exact trivial
  | cons item rest ih => exact ⟨grants.1, ih _ grants.2⟩

private theorem pop_data {a : Authority} (slots : List (GPR × Nat)) (s : Cpu)
    (grants : Crypto.Kzg.FrMul.X86_64.DataGrants a (slots.map popInstruction ++ [returnInstr]) s) :
    DataGrants a (slots.map popInstruction ++ [returnInstr]) s := by
  induction slots generalizing s with
  | nil => exact grants
  | cons item rest ih => exact ⟨grants.1, ih _ grants.2⟩

theorem opened_exec (s : Cpu) : execute (Crypto.P256.ModMul.X86_64.pushCode ++ allocate) s = opened s := rfl

namespace Invocation
variable {base : Val} (c : Invocation base)

attribute [local irreducible] opened loopStart loopEnd

theorem opened_stack : (opened c.cpu).regs.get .rsp = (stack c.cpu).base + 56#64 := by
  rw [c.opened_state.stack]
  change c.cpu.regs.get .rsp - 152#64 = c.cpu.regs.get .rsp - 208#64 + 56#64
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem workspace_word (w : Bool) (off : Nat) (fits : off + 8 ≤ 208) :
    DataPermitted c.authority ⟨w, (stack c.cpu).base + BitVec.ofNat 64 off, 8⟩ := by
  apply checked_access w c.stackValid _ off 8 fits
  cases w
  · exact c.frameRead
  · exact c.frameWrite

theorem push_grants : DataGrants c.authority Crypto.P256.ModMul.X86_64.pushCode c.cpu := by
  rw [push_shape]
  have stack : c.cpu.regs.get .rsp = (spillRegion c.cpu).base + BitVec.ofNat 64 (8 * saveSlots.length) := by
    rw [c.save_base]
    change c.cpu.regs.get .rsp = c.cpu.regs.get .rsp - 48#64 + 48#64
    rw [BitVec.sub_add_cancel]
  apply push_data saveSlots c.cpu
  apply Crypto.Kzg.FrMul.X86_64.push_grants saveSlots _ c.cpu c.live stack
  intro off fits
  exact checked_access true c.save_valid (fun p h => c.frameWrite p (c.save_inside p h)) off 8 fits

theorem entry_grants : DataGrants c.authority enter c.cpu := by
  rw [entry_split, data_grants_append, data_grants_append]
  refine ⟨⟨c.push_grants, ?_⟩, ?_⟩
  · exact ⟨empty_grant rfl, empty_grant rfl, empty_grant rfl, empty_grant rfl, trivial⟩
  · rw [opened_exec]
    let s := opened c.cpu
    let u := execute copyBase s
    have first := copy_control s .rdi .rsp 0 0 (fun i => if i = 0 then 3 else 4) (fun i => if i = 0 then 4 else 5)
      4 c.opened_state.live (by decide)
    have reads (i : Nat) (fits : i < 4) :
        DataPermitted c.authority ⟨false, s.regs.get .rdi + BitVec.ofNat 64 (0 + 8 * i), 8⟩ := by
      rw [c.opened_state.input]
      exact checked_access false c.source.extent c.source.read _ 8 (by change 0 + 8 * i + 8 ≤ 32; omega)
    have writes (i : Nat) (fits : i < 4) :
        DataPermitted c.authority ⟨true, s.regs.get .rsp + BitVec.ofNat 64 (0 + 8 * i), 8⟩ := by
      rw [c.opened_stack, BitVec.add_assoc, ← show BitVec.ofNat 64 56 = 56#64 from rfl, ← BitVec.ofNat_add]
      exact c.workspace_word true _ (by omega)
    have table (i : Nat) (fits : i < 4) :
        DataPermitted c.authority ⟨false, u.regs.get .r12 + BitVec.ofNat 64 (40 + 8 * i), 8⟩ := by
      have kept : u.regs.get .r12 = s.regs.get .r12 := first.regs .r12 (by decide)
      rw [kept, c.opened_state.table]
      exact checked_access false c.config.extent c.config.read _ 8 (by change 40 + 8 * i + 8 ≤ 104; omega)
    have accum (i : Nat) (fits : i < 4) :
        DataPermitted c.authority ⟨true, u.regs.get .rsp + BitVec.ofNat 64 (32 + 8 * i), 8⟩ := by
      have kept : u.regs.get .rsp = s.regs.get .rsp := first.regs .rsp (by decide)
      rw [kept, c.opened_stack, BitVec.add_assoc,
        ← show BitVec.ofNat 64 56 = 56#64 from rfl, ← BitVec.ofNat_add]
      exact c.workspace_word true _ (by omega)
    rw [data_grants_append, data_grants_append, execute_append]
    exact ⟨⟨copy_grants s .rdi .rsp 0 0 _ _ 4 c.opened_state.live (by decide) (by decide) ⟨reads, writes⟩,
      copy_grants u .r12 .rsp 40 32 _ _ 4 first.live (by decide) (by decide) ⟨table, accum⟩⟩,
      ⟨empty_grant rfl, trivial⟩⟩

theorem loop_stack_base : c.loopEnd.regs.get .rsp = (stack c.cpu).base + 56#64 := by
  rw [c.loop_stack, ← c.opened_state.stack]
  exact c.opened_stack

private theorem exit_data {a : Authority} (s : Cpu) (bottom : Val) (live : s.ms = none)
    (stackBase : s.regs.get .rsp = bottom + 56#64)
    (target : ∀ i < 4, DataPermitted a ⟨true, s.regs.get .rbx + BitVec.ofNat 64 (0 + 8 * i), 8⟩)
    (frame : ∀ off, off + 8 ≤ 208 → DataPermitted a ⟨false, bottom + BitVec.ofNat 64 off, 8⟩)
    (link : DataPermitted a ⟨false, bottom + BitVec.ofNat 64 208, 8⟩) : DataGrants a leave s := by
  let copied := execute outputCopy s
  let cleared := X86.step returnCode copied
  let restored := execute popLocal cleared
  have copy := copy_control s .rsp .rbx 32 0 (fun _ => 5) (fun i => if i = 0 then 3 else 4) 4 live (by decide)
  have source (i : Nat) (fits : i < 4) :
      DataPermitted a ⟨false, s.regs.get .rsp + BitVec.ofNat 64 (32 + 8 * i), 8⟩ := by
    rw [stackBase, BitVec.add_assoc, ← show BitVec.ofNat 64 56 = 56#64 from rfl, ← BitVec.ofNat_add]
    exact frame _ (by omega)
  obtain ⟨_, preserved, ok, _⟩ := successFrame copied copy.live
  have release := add_stack cleared ok
  have copyStack : copied.regs.get .rsp = s.regs.get .rsp := copy.regs .rsp (by decide)
  have liveBack : restored.ms = none := (congrArg Cpu.ms release).trans ok
  have spBack : restored.regs.get .rsp = bottom + BitVec.ofNat 64 160 := by
    change (execute popLocal cleared).regs.get .rsp = _
    rw [release, Regs.get_set_same, preserved, copyStack, stackBase, BitVec.add_assoc]
    rfl
  rw [exit_shape, data_grants_append, data_grants_append, execute_append, execute_append, restore_shape]
  refine ⟨⟨copy_grants s .rsp .rbx 32 0 _ _ 4 live (by decide) (by decide) ⟨source, target⟩,
    ⟨empty_grant rfl, empty_grant rfl, trivial⟩⟩, pop_data returnSlots restored
      (restore_grants returnSlots _ 160 restored liveBack spBack (by decide) (by decide) ?_)⟩
  intro j start aligned top
  change j + 8 ≤ 216 at top
  by_cases within : j + 8 ≤ 208
  · exact frame j within
  · have final : j = 208 := by omega
    exact final.symm ▸ link

private theorem exit_target (i : Nat) (fits : i < 4) :
    DataPermitted c.authority ⟨true, c.loopEnd.regs.get .rbx + BitVec.ofNat 64 (0 + 8 * i), 8⟩ := by
  rw [c.loop_dest]
  exact checked_access true c.result.extent c.result.write _ 8 (by change 0 + 8 * i + 8 ≤ 32; omega)

private theorem exit_link : DataPermitted c.authority ⟨false, (stack c.cpu).base + BitVec.ofNat 64 208, 8⟩ := by
  rw [show (stack c.cpu).base + BitVec.ofNat 64 208 = (returnSlot c.cpu).base from BitVec.sub_add_cancel ..]
  simpa only [show (returnSlot c.cpu).base + BitVec.ofNat 64 0 = (returnSlot c.cpu).base from BitVec.add_zero _]
    using checked_access false c.link.extent c.link.read 0 8 (by decide : 0 + 8 ≤ 8)

theorem exit_grants : DataGrants c.authority leave c.loopEnd :=
  exit_data c.loopEnd (stack c.cpu).base c.loop_completed.live c.loop_stack_base
    c.exit_target (c.workspace_word false) c.exit_link

def trace : List Event :=
  (publicEvents enter c.cpu ++ loopTrace 256 c.loopStart) ++ publicEvents leave c.loopEnd

theorem entry_path : LinkedReplay (familyAt base) c.authority c.cpu (publicEvents enter c.cpu) c.loopStart := by
  have start : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have live : (execute enter c.cpu).ms = none := c.exact_entry ▸ c.entered.live
  have path := fragment_replay entry_checked start c.code c.codeAccess c.entry_grants live
  rw [c.exact_entry] at path
  exact path

theorem execution : LinkedReplay (familyAt base) c.authority c.cpu c.trace c.returned := by
  let rights : ImageRights base c.authority := ⟨c.codeAccess, c.childAccess⟩
  have initial : ImagesLoaded base c.cpu := ⟨c.code, c.child⟩
  have front := c.entry_path
  have inside : LinkedReplay (familyAt base) c.authority c.loopStart (loopTrace 256 c.loopStart) c.loopEnd := by
    unfold loopEnd
    exact loop_replay rights 256 c.loopStart (by decide) (fun _ => c.loop_start_pc) c.entered.live
      (fun _ => c.entered.index) c.ready_round c.ready_access (initial.advance rights front)
  have before := front.append inside
  have atEnd := initial.advance rights before
  have replay := fragment_replay exit_checked c.loop_pc atEnd.wrapper c.codeAccess c.exit_grants c.returns.live
  exact before.append replay

end Invocation

end Crypto.Secp256k1.ModPow.X86_64
