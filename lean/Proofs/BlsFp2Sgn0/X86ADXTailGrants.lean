import Proofs.BlsFp2Sgn0.X86ADXResult

namespace Crypto.BlsFp2Sgn0.X86_64.ADX

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event)
open Crypto.BlsFpCanonical.X86_64.ADX (window pop_offset stackRelease suffixEvents)
open Crypto.HMACSHA256.X86_64 (staticEvents rangeAddresses rangeEvents returnSlots returnCode restoreEvents
  popInstruction pop_step restoreSlot releaseFrame release_step localAccesses)
open Crypto.Poly1305.X86_64 (loadWord saveWord load_word_effect)

def outputEvents (pc sp output : Val) : List Event :=
  staticEvents pc emit [[⟨false, sp, 8⟩], [], [], [⟨true, output, 8⟩]]

set_option maxRecDepth 15000 in
theorem emit_observations (s : Cpu) (live : s.ms = none) :
    observations emit s = outputEvents s.rip (s.regs.get .rsp) (s.regs.get .rbx) := by
  let load := step (loadWord .rcx .rsp 0 4) s
  have read := load_word_effect s .rcx .rsp 0 4 live
  have active : load.ms = none := (congrArg Cpu.ms read).trans live
  let maskOp : Instr := ⟨.bin .and .q (.reg .rcx) (.reg .r13), 3⟩
  let masked := step maskOp load
  have mask := step_and_reg_reg (s := load) (len := 3) .q .rcx .r13 active
  have active' : masked.ms = none := (congrArg Cpu.ms mask).trans active
  have joined := step_or_reg_reg (s := masked) (len := 3) .q .rcx .r12 active'
  change (_, _, _) :: (_, _, _) :: (_, _, _) :: rangeEvents [saveWord .rbx 0 .rcx 3]
    (step ⟨.bin .or .q (.reg .rcx) (.reg .r12), 3⟩ masked) = _
  rw [joined]
  dsimp only [masked, maskOp]
  rw [mask]
  dsimp only [load]
  rw [read]
  simp (config := {decide := true}) [emit, outputEvents, staticEvents, rangeAddresses, rangeEvents, localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, loadWord, saveWord, Crypto.ChaCha20.X86_64.fromReg,
    Ea.addr, Ea.offset, Size.bytes, Regs.get_set_ne, BitVec.add_assoc]

theorem emit_grants {base : Val} {c : Invocation base} {s : Cpu} (ready : BeforeEmit c s)
    {e : Event} (seen : e ∈ observations emit s) {a : DataAccess} (member : a ∈ e.2.2)
    (p : Val) (within : DataByte a p) : canonical p = true ∧
      if a.write then c.authority.writable p else c.authority.readable p := by
  rw [emit_observations s ready.live] at seen
  simp only [outputEvents, staticEvents, rangeAddresses, emit, List.zip_cons_cons, List.zip_nil_left,
    List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl
  · have form := List.mem_singleton.mp member
    have locate : s.regs.get .rsp = (wideStack c.cpu).base + 176#64 := ready.sp
    rw [form, locate] at within ⊢
    exact window false c.stackValid c.readStack 176 8 (by decide : 176 + 8 ≤ 288) p within
  · cases member
  · cases member
  · have form := List.mem_singleton.mp member
    rw [form, ready.output, ← BitVec.add_zero (outputRegion c.cpu).base] at within ⊢
    exact window true c.outputValid c.writeOutput 0 8 (by decide : 0 + 8 ≤ 8) p within

private theorem pop_observes (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none)
    (safe : ∀ slot ∈ slots, slot.1 ≠ .rsp) :
    rangeEvents (slots.map popInstruction ++ [⟨.ret, 1⟩]) s = restoreEvents s.rip (stack s) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    rw [List.map_cons, List.cons_append, rangeEvents, pop_step _ _ live]
    have running : (restoreSlot s slot).ms = none := live
    rw [ih _ running (fun p h => safe p (List.mem_cons_of_mem _ h))]
    have ptr : stack (restoreSlot s slot) = stack s + 8#64 := by
      unfold stack restoreSlot
      rw [Regs.get_set_ne _ _ _ _ (safe _ List.mem_cons_self), Regs.get_set_same]
    rw [ptr]
    rfl

theorem restore_observations (s : Cpu) (live : s.ms = none) :
    observations (returnCode 56 4) s = suffixEvents s.rip (stack s) := by
  change rangeEvents (stackRelease :: (returnSlots.map popInstruction ++ [⟨.ret, 1⟩])) s = _
  rw [rangeEvents, show step stackRelease s = releaseFrame s 56#64 4 from release_step _ _ _ live]
  have active : (releaseFrame s 56#64 4).ms = none := live
  rw [pop_observes _ _ active (by decide +kernel)]
  have ptr : stack (releaseFrame s 56#64 4) = stack s + 56#64 := Regs.get_set_same s.regs .rsp _
  rw [ptr]
  rfl

theorem restore_grants {base : Val} {c : Invocation base} {s : Cpu}
    (live : s.ms = none) (sp : stack s = (scratch c.cpu).base)
    {e : Event} (seen : e ∈ observations (returnCode 56 4) s) {a : DataAccess} (member : a ∈ e.2.2)
    (p : Val) (within : DataByte a p) : canonical p = true ∧
      if a.write then c.authority.writable p else c.authority.readable p := by
  rw [restore_observations s live, suffixEvents] at seen
  rcases List.mem_cons.mp seen with rfl | pops
  · cases member
  · obtain ⟨i, bound, form⟩ := pop_offset returnSlots _ _ pops member
    change i ≤ 6 at bound
    change a = ⟨false, s.regs.get .rsp + 56#64 + BitVec.ofNat 64 (8 * i), 8⟩ at form
    have locate : s.regs.get .rsp + 56#64 + BitVec.ofNat 64 (8 * i) =
        (wideStack c.cpu).base + BitVec.ofNat 64 (232 + 8 * i) := by
      rw [show s.regs.get .rsp = _ from sp, BitVec.ofNat_add, BitVec.add_assoc]
      simp only [scratch, Crypto.HMACSHA256.regionSlice, BitVec.add_assoc]
      rw [← BitVec.add_assoc 176#64 56#64]
      rfl
    rw [form, locate] at within ⊢
    exact window false c.stackValid c.readStack (232 + 8 * i) 8
      (by change 232 + 8 * i + 8 ≤ 288; omega) p within

end Crypto.BlsFp2Sgn0.X86_64.ADX
