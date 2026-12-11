import Proofs.X25519MulStandard.X86Reduction
import Proofs.Poly1305.X86BlocksAccess

namespace Crypto.X25519.Mul.Standard.X86_64


open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted localAccesses data_grants_append execute_append
  loadWord load_word_effect saveWord save_word_effect step_add_operand step_adc_operand)
open Crypto.X25519.MulA24.X86_64 (mov add adcHigh multiplyTop)
open Crypto.X25519.Add.X86_64 (captureCarry restrictCarry foldLow)

theorem pure_grants {code : List Instr}
    (pure : ∀ i ∈ code, ∀ s, localAccesses s i = some []) (a : Authority) (s : Cpu) :
    DataGrants a code s := by
  induction code generalizing s with
  | nil => trivial
  | cons i tail ih =>
    exact ⟨⟨[], pure i List.mem_cons_self s, by simp⟩,
      ih (fun j h => pure j (List.mem_cons_of_mem _ h)) (step i s)⟩

theorem add_grant {a : Authority} {s : Cpu} {i : Instr} {tail : List Instr} {event : DataAccess}
    (observed : localAccesses s i = some [event]) (grant : DataPermitted a event)
    (later : DataGrants a tail (step i s)) : DataGrants a (i :: tail) s :=
  ⟨⟨[event], observed, fun e h => (List.mem_singleton.mp h).symm ▸ grant⟩, later⟩

theorem no_data {a : Authority} {s : Cpu} {i : Instr} {tail : List Instr}
    (observed : localAccesses s i = some []) (later : DataGrants a tail (step i s)) :
    DataGrants a (i :: tail) s :=
  ⟨⟨[], observed, by simp⟩, later⟩

def StackReads (a : Authority) (stack : Val) : Prop :=
  ∀ i : Fin 8, DataPermitted a ⟨false, stack + BitVec.ofNat 64 (i.val * 8), 8⟩

def OutputGrants (a : Authority) (dst : Val) : Prop :=
  ∀ i : Fin 4, DataPermitted a ⟨true, dst + BitVec.ofNat 64 (i.val * 8), 8⟩

private theorem read_stack (s : Cpu) (off : Val) :
    localAccesses s (loadWord .rax .rsp off 5) = some [⟨false, s.regs.get .rsp + off, 8⟩] := by
  simp [loadWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

private theorem write_result (s : Cpu) (off : Val) (src : GPR) (width : Nat) :
    localAccesses s (saveWord .rdi off src width) = some [⟨true, s.regs.get .rdi + off, 8⟩] := by
  simp [saveWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

private theorem scale_column_grants (s : Cpu) (a : Authority) (carry target next : GPR) (off : Val)
    (grant : DataPermitted a ⟨false, s.regs.get .rsp + off, 8⟩) :
    DataGrants a (middlePartial carry target next off) s := by
  apply add_grant (read_stack _ _) grant
  apply pure_grants
  intro i present t
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem scale_first_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (grant : DataPermitted a ⟨false, s.regs.get .rsp + 32, 8⟩) :
    DataGrants a [⟨.mov .d (.reg .r11) (.imm 38), 6⟩, loadWord .rax .rsp 32 5, regMultiply,
      mov .r8 .rax, mov .r9 .rdx] s := by
  let moveFactor : Instr := ⟨.mov .d (.reg .r11) (.imm 38), 6⟩
  have stack : (step moveFactor s).regs.get .rsp = s.regs.get .rsp := by
    dsimp only [moveFactor]
    rw [step_mov_reg_imm _ _ _ live]
    rfl
  apply no_data rfl
  refine add_grant (read_stack _ _) (by rw [stack]; exact grant) ?_
  apply pure_grants
  intro i present t
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl <;> rfl

private theorem scan_live (s : Cpu) (live : s.ms = none) (off : Val) (r d n : GPR)
    (allowed : d ≠ .rsp) (last : n ≠ .rsp) :
    let t := execute (middlePartial r d n off) s
    t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none := by
  simp (config := {decide := true}) [middlePartial, execute, mov, add, adcHigh, load_word_effect,
    step_reg_multiply, step_add_operand, step_adc_operand, Op.lockIllegal, step_mov_reg_reg,
    Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Cpu.setMdPair,
    Value.writeView, live, Ne.symm allowed, Ne.symm last, allowed, last, Regs.get_set_ne, Live]

set_option maxHeartbeats 2000000 in
theorem scale_grants (s : Cpu) (a : Authority) (live : s.ms = none) (stack : StackReads a (s.regs.get .rsp)) :
    DataGrants a scaledHigh s := by
  unfold scaledHigh
  simp only [List.append_assoc, data_grants_append]
  refine ⟨scale_first_grants s a live (stack 4), ?_⟩
  let m := execute [⟨.mov .d (.reg .r11) (.imm 38), 6⟩, loadWord .rax .rsp 32 5, regMultiply,
    mov .r8 .rax, mov .r9 .rdx] s
  have mState : m.regs.get .rsp = s.regs.get .rsp ∧ m.ms = none := by
    simp (config := {decide := true}) [m, execute, mov, step_mov_reg_imm, step_mov_reg_reg,
      load_word_effect, step_reg_multiply, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.undefBit,
      Cpu.setFlags, Cpu.setMdPair, Op.lockIllegal, live, Regs.get_set_ne, Live]
  let p := execute (middlePartial .r9 .r9 .r10 40) m
  have pState := scan_live m mState.2 40 .r9 .r9 .r10 (by decide) (by decide)
  let q := execute (middlePartial .r10 .r10 .rcx 48) p
  have qState := scan_live p pState.2 48 .r10 .r10 .rcx (by decide) (by decide)
  change DataGrants a (middlePartial .r9 .r9 .r10 40) m ∧
    DataGrants a (middlePartial .r10 .r10 .rcx 48) p ∧
    DataGrants a [loadWord .rax .rsp 56 5, regMultiply, add .rax .rcx, adcHigh, mov .rcx .rax] q
  refine ⟨scale_column_grants m a _ _ _ _ (by rw [mState.1]; exact stack 5),
    scale_column_grants p a _ _ _ _ (by rw [pState.1, mState.1]; exact stack 6), ?_⟩
  apply add_grant (read_stack _ _) (by rw [qState.1, pState.1, mState.1]; exact stack 7)
  apply pure_grants
  intro i present t
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl <;> rfl

private def addStack (k : BinKind) (d : GPR) (off : Val) (width : Nat) : Instr :=
  ⟨.bin k .q (.reg d) (.mem (fromReg .rsp off)), width⟩

private theorem read_add (s : Cpu) (d : GPR) (off : Val) (width : Nat) (k : BinKind) :
    localAccesses s (addStack k d off width) =
      some [⟨false, s.regs.get .rsp + off, 8⟩] := by
  cases k <;>
    simp [addStack, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

set_option maxHeartbeats 2000000 in
theorem low_grants (s : Cpu) (a : Authority) (live : s.ms = none) (stack : StackReads a (s.regs.get .rsp)) :
    DataGrants a addLow s := by
  let p := step (addStack .add .r8 0 4) s
  let q := step (addStack .adc .r9 8 5) p
  let r := step (addStack .adc .r10 16 5) q
  have pState : p.regs.get .rsp = s.regs.get .rsp ∧ p.ms = none := by
    dsimp only [p]
    rw [addStack, step_add_operand _ _ _ _ live (by rfl)]
    exact ⟨rfl,live⟩
  have qState : q.regs.get .rsp = s.regs.get .rsp ∧ q.ms = none := by
    dsimp only [q]
    rw [addStack, step_adc_operand _ _ _ _ pState.2 (by rfl)]
    exact pState
  have rState : r.regs.get .rsp = s.regs.get .rsp ∧ r.ms = none := by
    dsimp only [r]
    rw [addStack, step_adc_operand _ _ _ _ qState.2 (by rfl)]
    exact qState
  change DataGrants a [addStack .add .r8 0 4, addStack .adc .r9 8 5, addStack .adc .r10 16 5,
    addStack .adc .rcx 24 5, adcHigh] s
  refine add_grant (read_add _ _ _ _ _) (stack 0) ?_
  change DataGrants a [addStack .adc .r9 8 5, addStack .adc .r10 16 5, addStack .adc .rcx 24 5, adcHigh] p
  refine add_grant (read_add _ _ _ _ _) (by rw [pState.1]; exact stack 1) ?_
  change DataGrants a [addStack .adc .r10 16 5, addStack .adc .rcx 24 5, adcHigh] q
  refine add_grant (read_add _ _ _ _ _) (by rw [qState.1]; exact stack 2) ?_
  change DataGrants a [addStack .adc .rcx 24 5, adcHigh] r
  exact add_grant (read_add _ _ _ _ _) (by rw [rState.1]; exact stack 3) (no_data rfl trivial)

theorem stores_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (output : OutputGrants a (s.regs.get .rdi)) : DataGrants a stores s := by
  let p := step (saveWord .rdi 0 .r8 3) s
  let q := step (saveWord .rdi 8 .r9 4) p
  let r := step (saveWord .rdi 16 .r10 4) q
  have pState : p.regs.get .rdi = s.regs.get .rdi ∧ p.ms = none := by
    dsimp only [p]
    rw [save_word_effect _ _ _ _ _ live]
    exact ⟨rfl,live⟩
  have qState : q.regs.get .rdi = s.regs.get .rdi ∧ q.ms = none := by
    dsimp only [q]
    rw [save_word_effect _ _ _ _ _ pState.2]
    exact pState
  have rState : r.regs.get .rdi = s.regs.get .rdi ∧ r.ms = none := by
    dsimp only [r]
    rw [save_word_effect _ _ _ _ _ qState.2]
    exact qState
  refine add_grant (write_result _ _ _ _) (output 0) ?_
  change DataGrants a [saveWord .rdi 8 .r9 4, saveWord .rdi 16 .r10 4, saveWord .rdi 24 .rcx 4] p
  refine add_grant (write_result _ _ _ _) (by rw [pState.1]; exact output 1) ?_
  change DataGrants a [saveWord .rdi 16 .r10 4, saveWord .rdi 24 .rcx 4] q
  refine add_grant (write_result _ _ _ _) (by rw [qState.1]; exact output 2) ?_
  change DataGrants a [saveWord .rdi 24 .rcx 4] r
  exact add_grant (write_result _ _ _ _) (by rw [rState.1]; exact output 3) trivial

theorem folds_grants (s : Cpu) (a : Authority) : DataGrants a (foldTop ++ foldLast) s := by
  apply pure_grants
  intro i present t
  simp only [foldTop, foldLast, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Crypto.X25519.Mul.Standard.X86_64
