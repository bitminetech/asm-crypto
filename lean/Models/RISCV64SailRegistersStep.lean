import Models.RISCV64SailRegistersALU
import Models.RISCV64SailRegistersControl

/-! The relation between Sail retirement and the SHA-256 symbolic CPU's
arithmetic steps, on the scalar instructions used as their decoder projection. -/

namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

/-- The symbolic arithmetic operands represented in Sail's instruction AST.
The only narrowing is on immediates, whose representability is checked below. -/
def arithmeticInstruction : Op → Option instruction
  | .add d x y => some (.Make_instruction_R (.RTYPE (.Regidx y, .Regidx x, .Regidx d, .ADD)))
  | .addw d x y => some (.Make_instruction_R (.RTYPEW (.Regidx y, .Regidx x, .Regidx d, .ADDW)))
  | .and d x y => some (.Make_instruction_R (.RTYPE (.Regidx y, .Regidx x, .Regidx d, .AND)))
  | .or d x y => some (.Make_instruction_R (.RTYPE (.Regidx y, .Regidx x, .Regidx d, .OR)))
  | .xor d x y => some (.Make_instruction_R (.RTYPE (.Regidx y, .Regidx x, .Regidx d, .XOR)))
  | .addi d x imm => some (.Make_instruction_I (.ITYPE (imm.setWidth 12, .Regidx x, .Regidx d, .ADDI)))
  | .andi d x imm => some (.Make_instruction_I (.ITYPE (imm.setWidth 12, .Regidx x, .Regidx d, .ANDI)))
  | .slli d x n => some (.Make_instruction_S (.SHIFTIOP (n, .Regidx x, .Regidx d, .SLLI)))
  | .srli d x n => some (.Make_instruction_S (.SHIFTIOP (n, .Regidx x, .Regidx d, .SRLI)))
  | .slliw d x n => some (.Make_instruction_S (.SHIFTIWOP (n, .Regidx x, .Regidx d, .SLLIW)))
  | .srliw d x n => some (.Make_instruction_S (.SHIFTIWOP (n, .Regidx x, .Regidx d, .SRLIW)))
  | .auipc d imm => some (.Make_instruction_U (.UTYPE (imm.extractLsb' 12 20, .Regidx d, .AUIPC)))
  | _ => none

def arithmeticImmediate : Op → Prop
  | .addi _ _ imm | .andi _ _ imm => (imm.setWidth 12).signExtend 64 = imm
  | .auipc _ imm => ((imm.extractLsb' 12 20) ++ 0#12).signExtend 64 = imm
  | _ => True

/-- A GPR write followed by retirement advances the symbolic PC by the
instruction width, preserves memory, and agrees on every architectural GPR. -/
theorem retireGpr (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (bytes : Nat) (i : instruction) (dst : Reg) (value : Addr)
    (hwrite : (executeSupported i).run (setNextPC m (s.advance bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.advance bytes).pc) dst value)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      RegistersAgree m' ((s.advance bytes).put dst value) ∧ m'.mem = m.mem ∧ SystemRegistersAgree m m' := by
  let pc := (s.advance bytes).pc
  let next := setNextPC m pc
  let written := writeGpr next dst value
  refine ⟨setPC written pc, ?_, ?_, ?_, ?_⟩
  · exact run_retireScalar m written s h bytes i pc hwrite (by simp [written, next])
  · exact ((h.next pc).put dst value).setPC pc
  · change (writeGpr next dst value).mem = m.mem
    rw [writeGpr_mem]
    rfl
  · exact ((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst value)).trans (SystemRegistersAgree.setPC written pc)

/-- The exact architectural write represented by a symbolic arithmetic instruction. -/
theorem run_sha_arithmetic (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (op : Op) (i : instruction) (hinst : arithmeticInstruction op = some i)
    (himm : arithmeticImmediate op) :
    ∃ dst value, (executeSupported i).run m = .ok (.Retire_Success ()) (writeGpr m dst value) ∧
      ∀ bytes, (⟨op, bytes⟩ : Instruction).step s = (s.advance bytes).put dst value := by
  cases op <;> simp only [arithmeticInstruction, Option.some.injEq, reduceCtorEq] at hinst
  all_goals subst i
  case add d x y =>
    exact ⟨d, _, run_RTYPE m s h d x y .ADD, fun _ => rfl⟩
  case and d x y =>
    exact ⟨d, _, run_RTYPE m s h d x y .AND, fun _ => rfl⟩
  case or d x y =>
    exact ⟨d, _, run_RTYPE m s h d x y .OR, fun _ => rfl⟩
  case xor d x y =>
    exact ⟨d, _, run_RTYPE m s h d x y .XOR, fun _ => rfl⟩
  case addw d x y =>
    exact ⟨d, _, run_RTYPEW m s h d x y .ADDW, fun _ => rfl⟩
  case slli d x y =>
    exact ⟨d, _, run_SHIFTIOP m s h d x y .SLLI, fun _ => rfl⟩
  case srli d x y =>
    exact ⟨d, _, run_SHIFTIOP m s h d x y .SRLI, fun _ => rfl⟩
  case slliw d x y =>
    exact ⟨d, _, run_SHIFTIWOP m s h d x y .SLLIW, fun _ => rfl⟩
  case srliw d x y =>
    exact ⟨d, _, run_SHIFTIWOP m s h d x y .SRLIW, fun _ => rfl⟩
  case addi d x y =>
    refine ⟨d, _, run_ITYPE m s h d x (y.setWidth 12) .ADDI, ?_⟩
    intro bytes
    simp only [Instruction.step]
    rw [show _ = y from himm]
  case andi d x y =>
    refine ⟨d, _, run_ITYPE m s h d x (y.setWidth 12) .ANDI, ?_⟩
    intro bytes
    simp only [Instruction.step]
    rw [show _ = y from himm]
  case auipc d y =>
    refine ⟨d, _, run_UTYPE m s h d (y.extractLsb' 12 20) .AUIPC, ?_⟩
    intro bytes
    exact congrArg (fun off => (s.advance bytes).put d (s.pc + off)) himm.symm

/-- Encodable symbolic arithmetic operands agree with the corresponding
Sail instruction on retirement, all GPRs, the PC, and unchanged memory. -/
theorem retireScalar_sha_arithmetic (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (bytes : Nat) (op : Op) (i : instruction) (hinst : arithmeticInstruction op = some i)
    (himm : arithmeticImmediate op) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      RegistersAgree m' ((⟨op, bytes⟩ : Instruction).step s) ∧ m'.mem = m.mem ∧ SystemRegistersAgree m m' := by
  let next := setNextPC m (s.advance bytes).pc
  obtain ⟨dst, value, hr, hs⟩ := run_sha_arithmetic next s (h.next _) op i hinst himm
  rw [hs bytes]
  exact retireGpr m s h bytes i dst value hr

/-- The same arithmetic correspondence for a compressed instruction whose
upstream Sail execution expands to the given arithmetic instruction. -/
theorem retireScalar_sha_arithmetic_expanded (m : RegisterMachine) (s : CPU)
    (h : RegistersAgree m s) (bytes : Nat) (op : Op) (i expanded : instruction)
    (hinst : arithmeticInstruction op = some expanded) (himm : arithmeticImmediate op)
    (hexpand : (executeSupported i).run (setNextPC m (s.advance bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (s.advance bytes).pc)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      RegistersAgree m' ((⟨op, bytes⟩ : Instruction).step s) ∧ m'.mem = m.mem ∧ SystemRegistersAgree m m' := by
  let pc := (s.advance bytes).pc
  let next := setNextPC m pc
  obtain ⟨dst, value, hr, hs⟩ := run_sha_arithmetic next s (h.next _) op expanded hinst himm
  let written := writeGpr next dst value
  rw [hs bytes]
  refine ⟨setPC written pc, ?_, ((h.next pc).put dst value).setPC pc, ?_, ?_⟩
  · exact run_retireScalar_expanded m written s h bytes i expanded pc hexpand hr
      (by simp [written, next])
  · change (writeGpr next dst value).mem = m.mem
    rw [writeGpr_mem]
    rfl
  · exact ((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst value)).trans (SystemRegistersAgree.setPC written pc)

/-- Sail's compressed nop leaves architectural registers unchanged and
advances the PC by the width of the compressed instruction. -/
theorem retireScalar_sha_nop (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (raw : BitVec 6) :
    ∃ m', (retireScalar 2 (.Make_instruction_C (.C_NOP raw))).run m = .ok true m' ∧
      RegistersAgree m' ((⟨.addi 0 0 0, 2⟩ : Instruction).step s) ∧
      m'.mem = m.mem ∧ SystemRegistersAgree m m' := by
  have hstep : (⟨.addi 0 0 0, 2⟩ : Instruction).step s = (s.advance 2).put 0 0 := by
    simp only [Instruction.step, reg_zero]
    rfl
  rw [hstep]
  exact retireGpr m s h 2 (.Make_instruction_C (.C_NOP raw)) 0 0 rfl

private theorem lookup_setNextPC_other (m : RegisterMachine) (pc : Addr) (r : Register)
    (h : .nextPC ≠ r) :
    (setNextPC m pc).regs.get? r = m.regs.get? r := by
  simp [setNextPC, Std.ExtDHashMap.get?_insert, h]

private def branchForm : Branch → bop
  | .eq => .BEQ
  | .ne => .BNE
  | .ltu => .BLTU
  | .geu => .BGEU

/-- Sail's branch updates the PC according to the symbolic predicate, using the
encoded immediate and the caller's actual instruction width. -/
theorem retireScalar_sha_branch (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (bytes : Nat) (test : Branch) (x y : Reg) (imm : BitVec 13) (misaValue : Addr)
    (haligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1)
    (hmisa : m.regs.get? .misa = some misaValue)
    (hzca : _get_Misa_C misaValue = 1#1) :
    let i : instruction := .Make_instruction_B (.BTYPE (imm, .Regidx y, .Regidx x, branchForm test))
    let op : Op := .branch test x y (imm.signExtend 64)
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      RegistersAgree m' ((⟨op, bytes⟩ : Instruction).step s) ∧ m'.mem = m.mem ∧ SystemRegistersAgree m m' := by
  let seqPC := (s.advance bytes).pc
  let dst := s.pc + imm.signExtend 64
  let next := setNextPC m seqPC
  have hn : RegistersAgree next s := h.next _
  have he := run_BTYPE next s hn x y imm (branchForm test) misaValue haligned
    ((lookup_setNextPC_other m seqPC .misa (by decide)).trans hmisa) hzca
  have ev :
      branchTaken (branchForm test) (s.reg x) (s.reg y) = test.taken (s.reg x) (s.reg y) := by
    cases test <;> rfl
  rw [ev] at he
  change ∃ m', _ ∧ RegistersAgree m' ((⟨.branch test x y (imm.signExtend 64), bytes⟩ :
    Instruction).step s) ∧ m'.mem = m.mem ∧ SystemRegistersAgree m m'
  by_cases ht : test.taken (s.reg x) (s.reg y) = true
  · simp only [ht, if_true] at he
    refine ⟨setPC (setNextPC next dst) dst, ?_, ?_, rfl, ?_⟩
    · exact run_retireScalar m _ s h bytes _ dst he (lookup_setNextPC next dst)
    · exact (hn.next dst).setPC dst
        |> fun hfinal => by simpa only [Instruction.step, ht, if_true] using hfinal
    · exact ((SystemRegistersAgree.setNextPC m seqPC).trans
        (SystemRegistersAgree.setNextPC next dst)).trans (SystemRegistersAgree.setPC _ dst)
  · simp only [ht] at he
    refine ⟨setPC next seqPC, ?_, ?_, rfl, ?_⟩
    · exact run_retireScalar m _ s h bytes _ seqPC he (lookup_setNextPC m seqPC)
    · exact hn.setPC seqPC
        |> fun hfinal => by simpa only [Instruction.step, ht, Bool.false_eq_true, ↓reduceIte, seqPC, CPU.advance] using hfinal
    · exact (SystemRegistersAgree.setNextPC m seqPC).trans (SystemRegistersAgree.setPC _ seqPC)

theorem retireScalar_sha_jump (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (bytes : Nat) (imm : BitVec 21) (misaValue : Addr)
    (haligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1)
    (hmisa : m.regs.get? .misa = some misaValue)
    (hzca : _get_Misa_C misaValue = 1#1) :
    ∃ m', (retireScalar bytes (.Make_instruction_J (.JAL (imm, .Regidx 0)))).run m = .ok true m' ∧
      RegistersAgree m' ((⟨.jump (imm.signExtend 64), bytes⟩ : Instruction).step s) ∧
      m'.mem = m.mem ∧ SystemRegistersAgree m m' := by
  let seqPC := (s.advance bytes).pc
  let dst := s.pc + imm.signExtend 64
  let next := setNextPC m seqPC
  have hn : RegistersAgree next s := h.next _
  have he := run_JAL next s hn 0 imm seqPC misaValue (lookup_setNextPC m seqPC) haligned
    ((lookup_setNextPC_other m seqPC .misa (by decide)).trans hmisa) hzca
  refine ⟨setPC (setNextPC next dst) dst, ?_, (hn.next dst).setPC dst, rfl, ?_⟩
  · apply run_retireScalar m _ s h bytes _ dst _ (lookup_setNextPC next dst)
    simpa [writeGpr, executeSupported, executeScalar, next, seqPC, dst] using he
  · exact ((SystemRegistersAgree.setNextPC m seqPC).trans
      (SystemRegistersAgree.setNextPC next dst)).trans (SystemRegistersAgree.setPC _ dst)

theorem retireScalar_sha_ret (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (bytes : Nat) (misaValue : Addr)
    (hmisa : m.regs.get? .misa = some misaValue)
    (hzca : _get_Misa_C misaValue = 1#1)
    (hpriv : m.regs.get? .cur_privilege = some .Machine)
    (hcfg : m.regs.get? .mseccfg = some 0) :
    ∃ m', (retireScalar bytes (.Make_instruction_J (.JALR (0, .Regidx 1, .Regidx 0)))).run m = .ok true m' ∧
      RegistersAgree m' ((⟨.ret, bytes⟩ : Instruction).step s) ∧ m'.mem = m.mem ∧ SystemRegistersAgree m m' := by
  let seqPC := (s.advance bytes).pc
  let dst := s.reg 1 &&& ~~~(1 : Addr)
  let next := setNextPC m seqPC
  have hn : RegistersAgree next s := h.next _
  have hcf := zicfilp_disabled_in_machine next
    ((lookup_setNextPC_other m seqPC .cur_privilege (by decide)).trans hpriv)
    ((lookup_setNextPC_other m seqPC .mseccfg (by decide)).trans hcfg)
  have he := run_JALR next s hn 0 1 0 seqPC misaValue (lookup_setNextPC m seqPC)
    ((lookup_setNextPC_other m seqPC .misa (by decide)).trans hmisa) hzca hcf
  refine ⟨setPC (setNextPC next dst) dst, ?_, (hn.next dst).setPC dst, rfl, ?_⟩
  · apply run_retireScalar m _ s h bytes _ dst _ (lookup_setNextPC next dst)
    simpa [writeGpr, executeSupported, executeScalar, next, seqPC, dst] using he
  · exact ((SystemRegistersAgree.setNextPC m seqPC).trans
      (SystemRegistersAgree.setNextPC next dst)).trans (SystemRegistersAgree.setPC _ dst)

/-- The general-jump, return, and conditional-branch Sail forms represented by
the symbolic control-flow operations. -/
def controlInstruction : Op → Option instruction
  | .branch test x y imm => some (.Make_instruction_B (.BTYPE (imm.setWidth 13, .Regidx y, .Regidx x, branchForm test)))
  | .jump imm => some (.Make_instruction_J (.JAL (imm.setWidth 21, .Regidx 0)))
  | .ret => some (.Make_instruction_J (.JALR (0, .Regidx 1, .Regidx 0)))
  | _ => none

/-- The branch or jump displacement must fit its instruction field and produce
an instruction-aligned target. JALR clears the low target bit itself. -/
def controlImmediate (s : CPU) : Op → Prop
  | .branch _ _ _ imm =>
    (imm.setWidth 13).signExtend 64 = imm ∧ Sail.BitVec.access (s.pc + imm) 0 = 0#1
  | .jump imm =>
    (imm.setWidth 21).signExtend 64 = imm ∧ Sail.BitVec.access (s.pc + imm) 0 = 0#1
  | _ => True

set_option maxRecDepth 4096 in
theorem retireScalar_sha_control (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (bytes : Nat) (op : Op) (i : instruction) (misaValue : Addr)
    (hinst : controlInstruction op = some i) (himm : controlImmediate s op)
    (hmisa : m.regs.get? .misa = some misaValue)
    (hzca : _get_Misa_C misaValue = 1#1)
    (hpriv : m.regs.get? .cur_privilege = some .Machine)
    (hcfg : m.regs.get? .mseccfg = some 0) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      RegistersAgree m' ((⟨op, bytes⟩ : Instruction).step s) ∧
      m'.mem = m.mem ∧ SystemRegistersAgree m m' := by
  cases op
  all_goals
    try
      change (none : Option instruction) = some i at hinst
      cases hinst
  case branch test x y imm =>
    injection hinst with hiInst
    subst i
    obtain ⟨hi, ha⟩ := himm
    have aligned : Sail.BitVec.access (s.pc + (imm.setWidth 13).signExtend 64) 0 = 0#1 :=
      by rw [hi]; exact ha
    simpa only [hi] using retireScalar_sha_branch m s h bytes test x y (imm.setWidth 13)
      misaValue aligned hmisa hzca
  case jump imm =>
    injection hinst with hiInst
    subst i
    obtain ⟨hi, ha⟩ := himm
    have aligned : Sail.BitVec.access (s.pc + (imm.setWidth 21).signExtend 64) 0 = 0#1 :=
      by rw [hi]; exact ha
    simpa only [hi] using retireScalar_sha_jump m s h bytes (imm.setWidth 21)
      misaValue aligned hmisa hzca
  case ret =>
    injection hinst with hiInst
    subst i
    exact retireScalar_sha_ret m s h bytes misaValue hmisa hzca hpriv hcfg

theorem sha_arithmetic_noRedirect (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (op : Op) (i : instruction) (hinst : arithmeticInstruction op = some i)
    (himm : arithmeticImmediate op) : NoRedirect m i := by
  obtain ⟨_, _, success, _⟩ := run_sha_arithmetic m s h op i hinst himm
  exact noRedirect_of_success success

theorem sha_control_noRedirect (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (op : Op) (i : instruction) (link misaValue : Addr)
    (hinst : controlInstruction op = some i) (himm : controlImmediate s op)
    (hlink : m.regs.get? .nextPC = some link)
    (hmisa : m.regs.get? .misa = some misaValue)
    (hzca : _get_Misa_C misaValue = 1#1)
    (hpriv : m.regs.get? .cur_privilege = some .Machine)
    (hcfg : m.regs.get? .mseccfg = some 0) :
    NoRedirect m i := by
  cases op
  all_goals
    try
      change (none : Option instruction) = some i at hinst
      cases hinst
  case branch test x y imm =>
    injection hinst with encoding
    subst i
    obtain ⟨hi, ha⟩ := himm
    have aligned : Sail.BitVec.access (s.pc + (imm.setWidth 13).signExtend 64) 0 = 0#1 := by
      rw [hi]
      exact ha
    exact noRedirect_of_success
      (run_BTYPE m s h x y (imm.setWidth 13) (branchForm test) misaValue aligned hmisa hzca)
  case jump imm =>
    injection hinst with encoding
    subst i
    obtain ⟨hi, ha⟩ := himm
    have aligned : Sail.BitVec.access (s.pc + (imm.setWidth 21).signExtend 64) 0 = 0#1 := by
      rw [hi]
      exact ha
    exact noRedirect_of_success (run_JAL m s h 0 (imm.setWidth 21) link misaValue hlink aligned hmisa hzca)
  case ret =>
    injection hinst with encoding
    subst i
    exact noRedirect_of_success
      (run_JALR m s h 0 1 0 link misaValue hlink hmisa hzca (zicfilp_disabled_in_machine m hpriv hcfg))

/-- MUL and MULHU are the low signed-product and high unsigned-product
encodings used by the RV64 Poly1305 routine. -/
def mulInstruction (high : Bool) (d x y : Reg) : instruction :=
  .Make_instruction_M (.MUL (.Regidx y, .Regidx x, .Regidx d,
    if high then ⟨.High, .Unsigned, .Unsigned⟩ else ⟨.Low, .Signed, .Signed⟩))

theorem retireScalar_mul (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (high : Bool) (d x y : Reg) :
    let product := (s.reg x).toNat * (s.reg y).toNat
    let value := BitVec.ofNat 64 (if high then product / 2 ^ 64 else product)
    ∃ m', (retireScalar 4 (mulInstruction high d x y)).run m = .ok true m' ∧
      RegistersAgree m' ((s.advance 4).put d value) ∧
      m'.mem = m.mem ∧ SystemRegistersAgree m m' := by
  intro product value
  apply retireGpr m s h 4 _ d value
  exact run_MUL _ s (h.next _) d x y high

end Crypto.RISCV64.SailPort
