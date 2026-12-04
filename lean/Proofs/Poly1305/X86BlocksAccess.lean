import Proofs.Poly1305.X86Fragments
import Proofs.Poly1305.X86BlocksFinish
import Proofs.Poly1305.X86BlocksEnter

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (DataByte operandAccess AccessForm accessForms)

def dataEvents : List Instr → Cpu → Option (List DataAccess)
  | [], _ => some []
  | i :: rest, s =>
    (localAccesses s i).bind fun here => (dataEvents rest (step i s)).map (here ++ ·)

theorem dataEvents_append (a b : List Instr) (s : Cpu) :
    dataEvents (a ++ b) s = (dataEvents a s).bind (fun here => (dataEvents b (execute a s)).map (here ++ ·)) := by
  induction a generalizing s with
  | nil => simp [dataEvents, execute]
  | cons i is ih =>
    simp only [List.cons_append, dataEvents, ih]
    change _ = ((localAccesses s i).bind fun here => (dataEvents is (step i s)).map (here ++ ·)).bind
      (fun here => (dataEvents b (execute is (step i s))).map (here ++ ·))
    cases localAccesses s i <;> cases dataEvents is (step i s) <;> cases dataEvents b (execute is (step i s)) <;>
      simp [List.append_assoc]

def DataPermitted (authority : Authority) (a : DataAccess) : Prop :=
  ∀ p, DataByte a p → canonical p = true ∧
    if a.write then authority.writable p else authority.readable p

theorem data_grants_of_events {authority : Authority} {ops : List Instr} {s : Cpu} {data : List DataAccess}
    (observed : dataEvents ops s = some data) (allowed : ∀ a ∈ data, DataPermitted authority a) :
    DataGrants authority ops s := by
  induction ops generalizing s data with
  | nil => trivial
  | cons i tail ih =>
    simp only [dataEvents, Option.bind_eq_some_iff] at observed
    obtain ⟨here, got, result⟩ := observed
    cases next : dataEvents tail (step i s) with
    | none => simp [next] at result
    | some later =>
      simp only [next, Option.map_some, Option.some.injEq] at result
      subst data
      exact ⟨⟨here, got, fun a hit => allowed a (List.mem_append_left _ hit)⟩,
        ih next (fun a hit => allowed a (List.mem_append_right _ hit))⟩

private def forms (i : Instr) : Option (List AccessForm) :=
  match i.op with
  | .muldiv .mul .q (.reg _ false) | .imulr .q _ (.reg _ false) _ | .cmov .ne .q _ (.reg _ false) => some []
  | .muldiv .mul .q (.mem ea) => if (Operand.mem ea).locked then none else some [⟨false, ea, 8⟩]
  | _ => accessForms i

private theorem forms_eval (i : Instr) (s : Cpu) (known : LocalForm i) :
    localAccesses s i = (forms i).map (List.map (AccessForm.eval s (s.rip + BitVec.ofNat 64 i.len))) := by
  cases known with
  | scalar sample =>
    have eqForms : forms i = accessForms i := by
      obtain ⟨op, len⟩ := i
      obtain ⟨shape, eq⟩ := sample
      change op = shape.op at eq
      subst op
      cases shape <;> rfl
    rw [scalar_accesses sample, Crypto.X86_64.dataAccesses_forms _ _ sample, eqForms]
  | conditional d r len eq => subst i; rfl
  | multiply r len eq => subst i; rfl
  | multiplyMemory ea len unlocked eq =>
    subst i
    simp [localAccesses, forms, unlocked, AccessForm.eval]
  | multiplyLow d r imm len eq => subst i; rfl

theorem local_data_arity (i : Instr) (s t : Cpu) (known : LocalForm i) :
    ((localAccesses s i).getD []).length = ((localAccesses t i).getD []).length := by
  rw [forms_eval i s known, forms_eval i t known]
  cases forms i <;> simp

theorem local_data_defined (i : Instr) (s : Cpu) (known : LocalForm i) :
    ∃ events, localAccesses s i = some events := by
  cases known with
  | scalar sample =>
    rw [scalar_accesses sample]
    exact Crypto.X86_64.scalar_accesses_defined _ _ sample
  | conditional _ _ _ eq | multiply _ _ eq | multiplyLow _ _ _ _ eq =>
    subst i
    exact ⟨[], rfl⟩
  | multiplyMemory ea len unlocked eq =>
    subst i
    exact ⟨[⟨false, ea.addr s (s.rip + BitVec.ofNat 64 len), 8⟩], by simp [localAccesses, unlocked]⟩

def dataFree (i : Instr) : Bool :=
  operationChecked i.op && (match forms i with | some [] => true | _ => false)

theorem empty_data (ops : List Instr) (s : Cpu) (checked : ops.all dataFree = true) :
    dataEvents ops s = some [] := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, dataFree] at checked
    have nilForms : forms i = some [] := by
      have noneUsed := checked.1.2
      split at noneUsed
      · assumption
      · contradiction
    have first := forms_eval i s (operation_checked checked.1.1)
    rw [nilForms] at first
    simp only [Option.map_some, List.map_nil] at first
    simp [dataEvents, first, ih (step i s) checked.2]

def readWord (address : Val) : DataAccess := ⟨false, address, 8⟩
def writeWord (address : Val) : DataAccess := ⟨true, address, 8⟩
def readByte (address : Val) : DataAccess := ⟨false, address, 1⟩
def writeByte (address : Val) : DataAccess := ⟨true, address, 1⟩

theorem zero_data (s : Cpu) : dataEvents zeroGuard s = some [] :=
  empty_data _ _ (by decide +kernel)

theorem full_data (s : Cpu) : dataEvents fullGuard s = some [] :=
  empty_data _ _ (by decide +kernel)

theorem select_data (s : Cpu) : dataEvents selectTail s = some [] :=
  empty_data _ _ (by decide +kernel)

theorem advance_data (s : Cpu) : dataEvents blockAdvance s = some [] :=
  empty_data _ _ (by decide +kernel)

theorem multiply_data (s : Cpu) : dataEvents (blockMultiply ++ blockFold) s = some [] :=
  empty_data _ _ (by decide +kernel)

theorem repeat_data (s : Cpu) : dataEvents [repeatBlocks] s = some [] :=
  empty_data _ _ (by decide +kernel)

set_option maxHeartbeats 3600000 in
theorem clear_data (s : Cpu) (live : s.ms = none) : dataEvents clearTail s =
    some [writeWord (s.regs.get .rsp), writeWord (s.regs.get .rsp + 8#64)] := by
  have sp : (step ⟨.mov .q (stackOperand 0#64) (.imm 0#64), 8⟩ s).regs.get .rsp = s.regs.get .rsp := by
    rw [step_mov _ _ _ _ live rfl rfl]
    rfl
  simp [dataEvents, clearTail, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    operandAccess, stackOperand, fromReg, Ea.addr, Ea.offset, writeWord, Size.bytes, BitVec.add_comm]
  exact sp

set_option maxHeartbeats 3600000 in
theorem copy_data (s : Cpu) (live : s.ms = none) : dataEvents copyTailByte s =
    some [readByte (s.regs.get .rsi + s.regs.get .rdx), writeByte (s.regs.get .rsp + s.regs.get .rdx)] := by
  have regs := copy_load_step s live
  simp (config := {decide := true}) [dataEvents, copyTailByte, copyLoad, copyStore,
    copyIncrement, copyCompare, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    operandAccess, stackByte, Ea.addr, Ea.offset, Scale.toVal, Size.bytes, readByte, writeByte]
  change (step copyLoad s).regs.get .rsp + (step copyLoad s).regs.get .rdx = _
  rw [regs, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide)]

private def addLo : Instr := ⟨.bin .add .q (.reg .r8) (keyOperand 0#64), 3⟩
private def addHi : Instr := ⟨.bin .adc .q (.reg .r9) (keyOperand 8#64), 4⟩
private def addPad : Instr := ⟨.bin .adc .q (.reg .r10) (.mem (fromReg .rsp 16#64)), 5⟩

set_option maxHeartbeats 4200000 in
theorem add_data (s : Cpu) (live : s.ms = none) : dataEvents blockAdd s =
    some [readWord (s.regs.get .rsi), readWord (s.regs.get .rsi + 8#64), readWord (s.regs.get .rsp + 16#64)] := by
  let a := step addLo s
  let b := step addHi a
  have lo := arithmetic_step addLo s [.r8] live rfl
  have hi := arithmetic_step addHi a [.r9] lo.live rfl
  have first : localAccesses s addLo = some [readWord (s.regs.get .rsi)] := by
    simp [addLo, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, operandAccess,
      keyOperand, fromReg, Ea.addr, Ea.offset, readWord, Size.bytes]
  have second : localAccesses a addHi = some [readWord (s.regs.get .rsi + 8#64)] := by
    have ptr : a.regs.get .rsi = s.regs.get .rsi := lo.regs _ (by simp)
    simp [addHi, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, operandAccess,
      keyOperand, fromReg, Ea.addr, Ea.offset, readWord, Size.bytes, ptr, BitVec.add_comm]
  have last : localAccesses b addPad = some [readWord (s.regs.get .rsp + 16#64)] := by
    have ptr : b.regs.get .rsp = s.regs.get .rsp := (hi.regs _ (by simp)).trans (lo.regs _ (by simp))
    simp [addPad, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, operandAccess,
      fromReg, Ea.addr, Ea.offset, readWord, Size.bytes, ptr, BitVec.add_comm]
  change dataEvents [addLo, addHi, addPad] s = _
  simp only [dataEvents, first, Option.bind_some, Option.map_some]
  change ([readWord (s.regs.get .rsi)] ++ ·) <$> ((localAccesses a addHi).bind
    (fun here => ((localAccesses b addPad).bind fun ks => some (ks ++ [])).map (here ++ ·))) = _
  simp [second, last]

theorem arithmetic_data (s : Cpu) (live : s.ms = none) : dataEvents arithmeticPath s =
    some [readWord (s.regs.get .rsi), readWord (s.regs.get .rsi + 8#64), readWord (s.regs.get .rsp + 16#64)] := by
  have code : arithmeticPath = blockAdd ++ (blockAdvance ++ (blockMultiply ++ blockFold)) := by
    simp only [arithmeticPath, List.append_assoc]
  simp [code, dataEvents_append blockAdd, dataEvents_append blockAdvance, add_data s live, advance_data, multiply_data]

end Crypto.Poly1305.X86_64
