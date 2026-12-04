import Proofs.KzgFrMul.X86Serial
import Proofs.ModularAdd.X86Replay
import Proofs.X86_64.PlatformFrame

namespace Crypto.Kzg.FrMul.X86_64

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (MemoryEffect ObservedByte ReadsAgree platformState scalar_platform_frame)

inductive LocalForm (i : Instr) : Prop where
  | base (form : Crypto.P256.ModAdd.X86_64.LocalForm i)
  | product (src : GPR) (length : Nat) (isProduct : i = ⟨.muldiv .mul .q (.reg src), length⟩)
  | factor (dst : GPR) (source : Ea) (length : Nat) (unlocked : source.lock = false)
      (isFactor : i = ⟨.imulr .q dst (.mem source) none, length⟩)

def instructionAllowed (op : Op) : Bool :=
  match op with
  | .muldiv .mul .q (.reg _ false) => true
  | .imulr .q _ (.mem source) none => !source.lock
  | _ => Crypto.P256.ModAdd.X86_64.operationChecked op

theorem allowed_form {i : Instr} (known : instructionAllowed i.op = true) : LocalForm i := by
  obtain ⟨op, length⟩ := i
  change instructionAllowed op = true at known
  unfold instructionAllowed at known
  split at known
  · exact .product _ _ rfl
  · exact .factor _ _ _ (by simpa using known) rfl
  · exact .base (Crypto.P256.ModAdd.X86_64.operation_checked known)

def dataAccesses (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  match i.op with
  | .muldiv .mul .q (.reg _ false) => some []
  | .imulr .q _ (.mem source) none => some [⟨false, source.addr s (s.rip + BitVec.ofNat 64 i.len), 8⟩]
  | _ => Crypto.P256.ModAdd.X86_64.dataAccesses s i

theorem base_accesses (s : Cpu) (i : Instr) (form : Crypto.P256.ModAdd.X86_64.LocalForm i) :
    dataAccesses s i = Crypto.P256.ModAdd.X86_64.dataAccesses s i := by
  cases form with
  | scalar attached =>
    obtain ⟨op, len⟩ := i
    obtain ⟨shape, eq⟩ := attached
    change op = shape.op at eq
    subst op
    cases shape <;> rfl
  | select _ _ _ _ _ same => subst i; rfl
  | selectRegister _ _ _ _ same => subst i; rfl

theorem local_accesses_overlay (s : Cpu) (m : Mem) (i : Instr) : dataAccesses {s with mem := m} i = dataAccesses s i := by
  unfold dataAccesses
  split <;> rfl

set_option maxRecDepth 12000 in
private theorem factor_memory (s : Cpu) (m : Mem) (dst : GPR) (source : Ea) (len : Nat)
    (live : s.ms = none) (unlocked : source.lock = false)
    (agree : ReadsAgree [⟨false, source.addr s (s.rip + BitVec.ofNat 64 len), 8⟩] s.mem m) :
    let i : Instr := ⟨.imulr .q dst (.mem source) none, len⟩
    (X86.step i s).mem = s.mem ∧ X86.step i {s with mem := m} = {X86.step i s with mem := m} := by
  dsimp only
  let address := source.addr s (s.rip + BitVec.ofNat 64 len)
  have value : m.readSize .q address = s.mem.readSize .q address :=
    Mem.readN_congr _ _ _ _ (fun j valid => agree _ ⟨_, List.mem_singleton_self _, rfl, j, valid, rfl⟩)
  have addr : source.addr {s with mem := m} (s.rip + BitVec.ofNat 64 len) = address := rfl
  have operand : ({s with mem := m} : Cpu).readOperand .q (s.rip + BitVec.ofNat 64 len) (.mem source) =
      s.readOperand .q (s.rip + BitVec.ofNat 64 len) (.mem source) := by
    change m.readSize .q (source.addr {s with mem := m} (s.rip + BitVec.ofNat 64 len)) = s.mem.readSize .q address
    rw [addr, value]
  have lock : (Operand.mem source).locked = false := unlocked
  have alive : Live s := live
  have overlayAlive : Live {s with mem := m} := live
  rw [step_imulr _ _ _ _ alive (by decide) lock, step_imulr _ _ _ _ overlayAlive (by decide) lock]
  constructor
  · rfl
  · rw [operand] <;> rfl

theorem memory_effect (i : Instr) (s : Cpu) (m : Mem) (data : List DataAccess) (form : LocalForm i)
    (live : s.ms = none) (access : dataAccesses s i = some data) (reads : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (X86.step i s).mem = effect.apply s.mem ∧
      X86.step i {s with mem := m} = {X86.step i s with mem := effect.apply m} := by
  cases form with
  | base core => exact Crypto.P256.ModAdd.X86_64.local_memory_effect s m i data core live (base_accesses s i core ▸ access) reads
  | product src len shape =>
    subst i
    exact Crypto.Poly1305.X86_64.local_memory_effect _ _ _ _ (.multiply src len rfl) live access reads
  | factor dst src len unlocked shape =>
    subst i
    have listed : some [⟨false, src.addr s (s.rip + BitVec.ofNat 64 len), 8⟩] = some data := access
    have shape := Option.some.inj listed
    subst data
    obtain ⟨frame, overlay⟩ := factor_memory s m dst src len live unlocked reads
    exact ⟨.none, fun _ impossible => impossible.elim, frame, overlay⟩

theorem LocalForm.next_pc {s : Cpu} {i : Instr} (form : LocalForm i) (live : s.ms = none)
    (after : (X86.step i s).ms = none) (linear : Crypto.X86_64.linear i = true) :
    (X86.step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  cases form with
  | base core => exact core.next_pc live after linear
  | product src length shape =>
    subst i
    change (X86.step (Crypto.X86_64.mulOperand (.reg src) length) s).rip = _
    rw [Crypto.X86_64.step_multiply s (.reg src) length live rfl] <;> rfl
  | factor dst src length unlocked shape =>
    subst i
    rw [step_imulr _ _ _ _ (show Live s from live) (by decide) (show (Operand.mem src).locked = false from unlocked)] <;> rfl

theorem LocalForm.platform {s : Cpu} {i : Instr} (form : LocalForm i) (live : s.ms = none) :
    platformState (X86.step i s) = platformState s := by
  cases form with
  | base core =>
    cases core with
    | scalar checked => exact scalar_platform_frame _ _ checked
    | select _ _ _ _ unlocked shape =>
      subst i
      simp [X86.step, Cpu.stopped, live, Op.lockIllegal, unlocked, Cpu.setRip, Cpu.setReg, platformState]
    | selectRegister _ _ _ _ shape =>
      subst i
      simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Cpu.setRip, Cpu.setReg, platformState]
  | product src length shape =>
    subst i
    change platformState (X86.step (Crypto.X86_64.mulOperand (.reg src) length) s) = _
    rw [Crypto.X86_64.step_multiply s (.reg src) length live rfl] <;> rfl
  | factor dst src length unlocked shape =>
    subst i
    rw [step_imulr _ _ _ _ (show Live s from live) (by decide) (show (Operand.mem src).locked = false from unlocked)] <;> rfl

end Crypto.Kzg.FrMul.X86_64
