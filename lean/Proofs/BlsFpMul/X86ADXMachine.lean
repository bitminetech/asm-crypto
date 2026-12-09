import Proofs.BlsFpMul.X86ADXSteps
import Proofs.KzgFrMul.X86Machine

namespace Crypto.BlsFpMul.X86_64.ADX

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (MemoryEffect ObservedByte ReadsAgree platformState)

inductive LocalForm (i : Instr) : Prop where
  | base (form : Crypto.Kzg.FrMul.X86_64.LocalForm i)
  | dual (chain : Bool) (dst src : GPR) (len : Nat) (shape : i = ⟨.adx chain .q dst (.reg src), len⟩)
  | wide (source : Ea) (len : Nat) (unlocked : source.lock = false)
      (shape : i = ⟨.mulx .q .rbp .rax (.mem source), len⟩)

def instructionAllowed (op : Op) : Bool :=
  match op with
  | .adx _ .q _ (.reg _ false) => true
  | .mulx .q .rbp .rax (.mem source) => !source.lock
  | _ => Crypto.Kzg.FrMul.X86_64.instructionAllowed op

theorem allowed_form {i : Instr} (known : instructionAllowed i.op = true) : LocalForm i := by
  obtain ⟨op, len⟩ := i
  change instructionAllowed op = true at known
  unfold instructionAllowed at known
  split at known
  · exact .dual _ _ _ _ rfl
  · exact .wide _ _ (by simpa using known) rfl
  · exact .base (Crypto.Kzg.FrMul.X86_64.allowed_form known)

def dataAccesses (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  match i.op with
  | .adx _ .q _ (.reg _ false) => some []
  | .mulx .q .rbp .rax (.mem source) => some [⟨false, source.addr s (s.rip + BitVec.ofNat 64 i.len), 8⟩]
  | _ => Crypto.Kzg.FrMul.X86_64.dataAccesses s i

theorem local_accesses_overlay (s : Cpu) (m : Mem) (i : Instr) : dataAccesses {s with mem := m} i = dataAccesses s i := by
  unfold dataAccesses
  split <;> first | rfl | exact Crypto.Kzg.FrMul.X86_64.local_accesses_overlay s m i

theorem wide_memory (s : Cpu) (m : Mem) (source : Ea) (len : Nat) (live : s.ms = none)
    (unlocked : source.lock = false)
    (agree : ReadsAgree [⟨false, source.addr s (s.rip + BitVec.ofNat 64 len), 8⟩] s.mem m) :
    let i : Instr := ⟨.mulx .q .rbp .rax (.mem source), len⟩
    (X86.step i s).mem = s.mem ∧ X86.step i {s with mem := m} = {X86.step i s with mem := m} := by
  dsimp only
  let addr := source.addr s (s.rip + BitVec.ofNat 64 len)
  have value : m.readSize .q addr = s.mem.readSize .q addr :=
    Mem.readN_congr _ _ _ _ (fun j valid => agree _ ⟨_, List.mem_singleton_self _, rfl, j, valid, rfl⟩)
  have operand : ({s with mem := m} : Cpu).readOperand .q (s.rip + BitVec.ofNat 64 len) (.mem source) =
      s.readOperand .q (s.rip + BitVec.ofNat 64 len) (.mem source) := by
    change m.readSize .q (source.addr {s with mem := m} (s.rip + BitVec.ofNat 64 len)) = s.mem.readSize .q addr
    exact value
  rw [mulx_memory s source len live unlocked, mulx_memory {s with mem := m} source len live unlocked]
  constructor
  · rfl
  · dsimp only
    rw [operand]
    rfl

theorem memory_effect (i : Instr) (s : Cpu) (m : Mem) (data : List DataAccess) (form : LocalForm i)
    (live : s.ms = none) (access : dataAccesses s i = some data) (reads : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (X86.step i s).mem = effect.apply s.mem ∧
      X86.step i {s with mem := m} = {X86.step i s with mem := effect.apply m} := by
  cases form with
  | base core =>
    have same : dataAccesses s i = Crypto.Kzg.FrMul.X86_64.dataAccesses s i := by
      cases core with
      | base f =>
        cases f with
        | scalar attached =>
          obtain ⟨op, len⟩ := i
          obtain ⟨shape, eq⟩ := attached
          change op = shape.op at eq
          subst op
          cases shape <;> rfl
        | select _ _ _ _ _ shape => subst i; rfl
        | selectRegister _ _ _ _ shape => subst i; rfl
      | product _ _ shape => subst i; rfl
      | factor _ _ _ _ shape => subst i; rfl
    exact Crypto.Kzg.FrMul.X86_64.memory_effect i s m data core live (same ▸ access) reads
  | dual chain dst src len shape =>
    subst i
    cases chain <;>
      simp [dataAccesses] at access <;> subst data <;>
      refine ⟨.none, fun _ impossible => impossible.elim, ?_, ?_⟩ <;>
      simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
        MemoryEffect.apply, Cpu.getReg, Cpu.readOperand]
  | wide source len unlocked shape =>
    subst i
    have listed : some [⟨false, source.addr s (s.rip + BitVec.ofNat 64 len), 8⟩] = some data := access
    have eq := Option.some.inj listed
    subst data
    obtain ⟨frame, overlay⟩ := wide_memory s m source len live unlocked reads
    exact ⟨.none, fun _ impossible => impossible.elim, frame, overlay⟩

theorem LocalForm.next_pc {s : Cpu} {i : Instr} (form : LocalForm i) (live : s.ms = none)
    (after : (X86.step i s).ms = none) (linear : Crypto.X86_64.linear i = true) :
    (X86.step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  cases form with
  | base f => exact f.next_pc live after linear
  | dual chain dst src len shape =>
    subst i; cases chain <;> simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Cpu.setFlags, Cpu.setReg, Cpu.setRip]
  | wide src len unlocked shape =>
    subst i; rw [mulx_memory _ _ _ live unlocked]; rfl

theorem LocalForm.platform {s : Cpu} {i : Instr} (form : LocalForm i) (live : s.ms = none) :
    platformState (X86.step i s) = platformState s := by
  cases form with
  | base f => exact f.platform live
  | dual chain dst src len shape =>
    subst i; cases chain <;> simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Cpu.setFlags, Cpu.setReg, Cpu.setRip, platformState]
  | wide src len unlocked shape =>
    subst i; rw [mulx_memory _ _ _ live unlocked]; rfl

end Crypto.BlsFpMul.X86_64.ADX
