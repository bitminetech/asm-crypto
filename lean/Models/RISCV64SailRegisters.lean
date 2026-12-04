import LeanRV64D.InstsEnd
import Mathlib.Tactic.IntervalCases
import Models.RISCV64SHA256

/-! Register and program-counter correspondence for the upstream Sail sequential machine. -/

namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev RegisterMachine := SequentialState RegisterType trivialChoiceSource

private abbrev Gpr := {r : Register // RegisterType r = Addr}

/-- x0 has no backing storage. Its index uses a dummy key and is handled before
any register-map access. -/
private def gpr (r : Reg) : Gpr :=
  match r.toNat with
  | 0 => ⟨.misa, rfl⟩
  | 1 => ⟨.x1, rfl⟩
  | 2 => ⟨.x2, rfl⟩
  | 3 => ⟨.x3, rfl⟩
  | 4 => ⟨.x4, rfl⟩
  | 5 => ⟨.x5, rfl⟩
  | 6 => ⟨.x6, rfl⟩
  | 7 => ⟨.x7, rfl⟩
  | 8 => ⟨.x8, rfl⟩
  | 9 => ⟨.x9, rfl⟩
  | 10 => ⟨.x10, rfl⟩
  | 11 => ⟨.x11, rfl⟩
  | 12 => ⟨.x12, rfl⟩
  | 13 => ⟨.x13, rfl⟩
  | 14 => ⟨.x14, rfl⟩
  | 15 => ⟨.x15, rfl⟩
  | 16 => ⟨.x16, rfl⟩
  | 17 => ⟨.x17, rfl⟩
  | 18 => ⟨.x18, rfl⟩
  | 19 => ⟨.x19, rfl⟩
  | 20 => ⟨.x20, rfl⟩
  | 21 => ⟨.x21, rfl⟩
  | 22 => ⟨.x22, rfl⟩
  | 23 => ⟨.x23, rfl⟩
  | 24 => ⟨.x24, rfl⟩
  | 25 => ⟨.x25, rfl⟩
  | 26 => ⟨.x26, rfl⟩
  | 27 => ⟨.x27, rfl⟩
  | 28 => ⟨.x28, rfl⟩
  | 29 => ⟨.x29, rfl⟩
  | 30 => ⟨.x30, rfl⟩
  | _ => ⟨.x31, rfl⟩

private def gprIndex : Register → Reg
  | .x1 => 1
  | .x2 => 2
  | .x3 => 3
  | .x4 => 4
  | .x5 => 5
  | .x6 => 6
  | .x7 => 7
  | .x8 => 8
  | .x9 => 9
  | .x10 => 10
  | .x11 => 11
  | .x12 => 12
  | .x13 => 13
  | .x14 => 14
  | .x15 => 15
  | .x16 => 16
  | .x17 => 17
  | .x18 => 18
  | .x19 => 19
  | .x20 => 20
  | .x21 => 21
  | .x22 => 22
  | .x23 => 23
  | .x24 => 24
  | .x25 => 25
  | .x26 => 26
  | .x27 => 27
  | .x28 => 28
  | .x29 => 29
  | .x30 => 30
  | .x31 => 31
  | _ => 0

private theorem forall_reg {P : Reg → Prop}
    (h : ∀ n : Nat, n < 32 → P (BitVec.ofNat 5 n)) (r : Reg) : P r := by
  simpa using h r.toNat r.isLt

private theorem gpr_index (r : Reg) : gprIndex (gpr r).val = r := by
  refine forall_reg (P := fun r => gprIndex (gpr r).val = r) ?_ r
  intro n hn
  interval_cases n <;> rfl

private theorem gpr_injective {r s : Reg} (h : (gpr r).val = (gpr s).val) : r = s := by
  simpa only [gpr_index] using congrArg gprIndex h

private theorem gpr_ne_pc (r : Reg) : (gpr r).val ≠ .PC := by
  refine forall_reg (P := fun r => (gpr r).val ≠ .PC) ?_ r
  intro n hn
  interval_cases n <;> decide

private theorem gpr_ne_nextPC (r : Reg) : (gpr r).val ≠ .nextPC := by
  refine forall_reg (P := fun r => (gpr r).val ≠ .nextPC) ?_ r
  intro n hn
  interval_cases n <;> decide

/-- Architectural x0 reads as zero, independently of the Sail register map. -/
def readGpr (m : RegisterMachine) (r : Reg) : Option Addr :=
  if r = 0 then some 0 else (m.regs.get? (gpr r).val).map (cast (gpr r).property)

/-- The architectural view of the Sail PC and integer registers. -/
structure RegistersAgree (m : RegisterMachine) (s : CPU) : Prop where
  pc : m.regs.get? .PC = some s.pc
  gprs : ∀ r, readGpr m r = some (s.reg r)

/-- The exact Sail state after a successful integer register write. -/
def writeGpr (m : RegisterMachine) (r : Reg) (v : Addr) : RegisterMachine :=
  if r = 0 then m else
    { m with regs := m.regs.insert (gpr r).val (cast (gpr r).property.symm v) }

@[simp] theorem readGpr_zero (m : RegisterMachine) : readGpr m 0 = some 0 := by
  simp [readGpr]

theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : RegisterMachine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

theorem run_pure {α : Type} (a : α) (m : RegisterMachine) :
    (pure a : SailM α).run m = .ok a m := rfl

theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : RegisterMachine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

theorem run_andM (x y : SailM Bool) (m : RegisterMachine) :
    ((x <&&> y : SailM Bool).run m) = match x.run m with
    | .ok true m' => y.run m'
    | .ok false m' => .ok false m'
    | .error e m' => .error e m' := by
  simp only [andM, run_bind]
  cases h : x.run m with
  | ok b m' => cases b <;> rfl
  | error e m' => rfl

theorem run_orM (x y : SailM Bool) (m : RegisterMachine) :
    ((x <||> y : SailM Bool).run m) = match x.run m with
    | .ok true m' => .ok true m'
    | .ok false m' => y.run m'
    | .error e m' => .error e m' := by
  simp only [orM, run_bind]
  cases h : x.run m with
  | ok b m' => cases b <;> rfl
  | error e m' => rfl

/-- `<&&>` with a pure first operand: an `if`, so that both arms can meet. -/
theorem run_andM_pure (b : Bool) (y : SailM Bool) (m : RegisterMachine) :
    ((pure b <&&> y : SailM Bool).run m) = if b = true then y.run m else .ok false m := by
  cases b <;> rfl

/-- `<||>` with a pure first operand. -/
theorem run_orM_pure (b : Bool) (y : SailM Bool) (m : RegisterMachine) :
    ((pure b <||> y : SailM Bool).run m) = if b = true then .ok true m else y.run m := by
  cases b <;> rfl

/-- The same inside `SailME` (for Sail functions that use early return). -/
theorem run_exceptT_andM_pure {ε : Type} (b : Bool) (y : ExceptT ε SailM Bool) (m : RegisterMachine) :
    ((ExceptT.run (pure b <&&> y : ExceptT ε SailM Bool)).run m) =
      if b = true then (ExceptT.run y).run m else .ok (.ok false) m := by
  cases b <;> rfl

theorem run_exceptT_orM_pure {ε : Type} (b : Bool) (y : ExceptT ε SailM Bool) (m : RegisterMachine) :
    ((ExceptT.run (pure b <||> y : ExceptT ε SailM Bool)).run m) =
      if b = true then .ok (.ok true) m else (ExceptT.run y).run m := by
  cases b <;> rfl

theorem lift_sail {α β : Type} (a : SailM α) :
    (monadLift a : SailME β α) = ExceptT.lift a := rfl

theorem run_readRegister (m : RegisterMachine) (r : Register) (v : RegisterType r)
    (h : m.regs.get? r = some v) :
    (LeanRV64D.readReg r).run m = .ok v m := by
  unfold LeanRV64D.readReg PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM RegisterMachine).run m = .ok m m := rfl
  rw [hg]
  simp only
  rw [h]
  rfl

theorem run_readGpr (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s) (r : Reg) :
    (rX_bits (.Regidx r)).run m = .ok (s.reg r) m := by
  refine (forall_reg (P := fun r => readGpr m r = some (s.reg r) →
    (rX_bits (.Regidx r)).run m = .ok (s.reg r) m) ?_ r) (h.gprs r)
  intro n hn
  interval_cases n
  · intro _
    change (rX_bits (.Regidx 0)).run m = .ok (s.reg 0) m
    rw [reg_zero]
    rfl
  all_goals
    intro hx
    dsimp only [readGpr, gpr] at hx
    simp at hx
    first
      | simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
          run_readRegister _ _ _ hx]
      | (obtain ⟨a, ha, hav⟩ := hx
         have key := run_readRegister _ _ _ ha
         simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, ← hav]
         exact key)

theorem run_writeGpr (m : RegisterMachine) (r : Reg) (v : Addr) :
    (wX_bits (.Regidx r) v).run m = .ok () (writeGpr m r v) := by
  refine forall_reg (P := fun r =>
    (wX_bits (.Regidx r) v).run m = .ok () (writeGpr m r v)) ?_ r
  intro n hn
  interval_cases n <;> rfl

/-- Sail's multiplication helpers produce `BitVec Functions.xlen`, which simp
does not identify with `Addr` (the width is not reducible). -/
theorem run_writeGpr_xlen (m : RegisterMachine) (r : Reg) (v : BitVec Functions.xlen) :
    (wX_bits (.Regidx r) v).run m = .ok () (writeGpr m r v) := run_writeGpr m r v

private theorem get_insert_other
    (m : RegisterMachine) (a b : Register) (v : RegisterType a) (h : a ≠ b) :
    (m.regs.insert a v).get? b = m.regs.get? b := by
  rw [Std.ExtDHashMap.get?_insert]
  simp [h]

@[simp] theorem writeGpr_mem (m : RegisterMachine) (r : Reg) (v : Addr) :
    (writeGpr m r v).mem = m.mem := by
  simp [writeGpr]
  split <;> rfl

theorem RegistersAgree.put {m : RegisterMachine} {s : CPU}
    (h : RegistersAgree m s) (d : Reg) (v : Addr) :
    RegistersAgree (writeGpr m d v) (s.put d v) := by
  constructor
  · rw [pc_put]
    unfold writeGpr
    split
    · exact h.pc
    · exact (get_insert_other m _ _ _ (gpr_ne_pc d)).trans h.pc
  · intro r
    rw [reg_put]
    by_cases hz : r = 0#5
    · simp [readGpr, hz]
    by_cases hr : r = d
    · subst r
      simp [readGpr, writeGpr, hz]
    by_cases hd : d = 0#5
    · simpa [writeGpr, hd, hz, hr] using h.gprs r
    · change r ≠ (0 : Reg) at hz
      change d ≠ (0 : Reg) at hd
      have hkey : (gpr d).val ≠ (gpr r).val := fun e => hr (gpr_injective e).symm
      simpa only [writeGpr, if_neg hd, readGpr, if_neg hz, if_neg hr,
        get_insert_other m _ _ _ hkey] using h.gprs r

/-- The state update performed by Sail's `set_next_pc`. -/
def setNextPC (m : RegisterMachine) (value : Addr) : RegisterMachine :=
  { m with regs := m.regs.insert .nextPC value }

/-- The state update performed by Sail's `tick_pc`. -/
def setPC (m : RegisterMachine) (value : Addr) : RegisterMachine :=
  { m with regs := m.regs.insert .PC value }

theorem RegistersAgree.next {m : RegisterMachine} {s : CPU}
    (h : RegistersAgree m s) (value : Addr) : RegistersAgree (setNextPC m value) s := by
  constructor
  · exact (get_insert_other m _ _ _ (by decide : Register.nextPC ≠ .PC)).trans h.pc
  · intro r
    simpa only [readGpr, setNextPC,
      get_insert_other m _ _ _ (Ne.symm (gpr_ne_nextPC r))] using h.gprs r

theorem RegistersAgree.setPC {m : RegisterMachine} {s : CPU}
    (h : RegistersAgree m s) (value : Addr) :
    RegistersAgree (setPC m value) { s with pc := value } := by
  constructor
  · exact Std.ExtDHashMap.get?_insert_self
  · intro r
    simpa only [readGpr, SailPort.setPC, CPU.reg,
      get_insert_other m _ _ _ (Ne.symm (gpr_ne_pc r))] using h.gprs r

theorem run_get_arch_pc (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s) :
    (get_arch_pc ()).run m = .ok s.pc m :=
  run_readRegister m .PC _ h.pc

theorem run_set_next_pc (m : RegisterMachine) (value : Addr) :
    (set_next_pc value).run m = .ok () (setNextPC m value) := rfl

theorem run_tick_pc (m : RegisterMachine) (value : Addr)
    (h : m.regs.get? .nextPC = some value) :
    (tick_pc ()).run m = .ok () (setPC m value) := by
  unfold tick_pc
  rw [run_bind, run_readRegister m .nextPC value h]
  simp only [run_bind]
  have hw : (LeanRV64D.writeReg .PC value).run m = .ok PUnit.unit (setPC m value) := rfl
  rw [hw]
  simp only
  rw [run_readRegister (setPC m value) .PC value Std.ExtDHashMap.get?_insert_self]
  rfl

@[simp] theorem lookup_setNextPC (m : RegisterMachine) (value : Addr) :
    (setNextPC m value).regs.get? .nextPC = some value :=
  Std.ExtDHashMap.get?_insert_self

@[simp] theorem lookup_writeGpr_nextPC (m : RegisterMachine) (d : Reg) (v : Addr) :
    (writeGpr m d v).regs.get? .nextPC = m.regs.get? .nextPC := by
  unfold writeGpr
  split
  · rfl
  · exact get_insert_other m _ _ _ (gpr_ne_nextPC d)

theorem run_bind_ok {α β : Type} (a : SailM α) (k : α → SailM β)
    (m m' : RegisterMachine) (v : α) (h : a.run m = .ok v m') :
    ((a >>= k : SailM β).run m) = (k v).run m' := by
  rw [run_bind, h]

/-- A Sail register outside the architectural integer and PC updates. -/
def IsSystemRegister (r : Register) : Prop :=
  r ≠ .PC ∧ r ≠ .nextPC ∧ gprIndex r = 0

instance (r : Register) : Decidable (IsSystemRegister r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Equality of the processor's system registers across a scalar step. -/
def SystemRegistersAgree (m m' : RegisterMachine) : Prop :=
  ∀ r, IsSystemRegister r → m'.regs.get? r = m.regs.get? r

theorem SystemRegistersAgree.trans {m m' m'' : RegisterMachine}
    (h₁ : SystemRegistersAgree m m') (h₂ : SystemRegistersAgree m' m'') :
    SystemRegistersAgree m m'' :=
  fun r hr => (h₂ r hr).trans (h₁ r hr)

theorem SystemRegistersAgree.writeGpr (m : RegisterMachine) (d : Reg) (v : Addr) :
    SystemRegistersAgree m (writeGpr m d v) := by
  intro r hr
  unfold SailPort.writeGpr
  split
  · rfl
  · rename_i hd
    apply get_insert_other
    intro e
    apply hd
    rw [← gpr_index d, e]
    exact hr.2.2

theorem SystemRegistersAgree.setNextPC (m : RegisterMachine) (v : Addr) :
    SystemRegistersAgree m (setNextPC m v) := by
  intro r hr
  exact get_insert_other m _ _ _ (Ne.symm hr.2.1)

theorem SystemRegistersAgree.setPC (m : RegisterMachine) (v : Addr) :
    SystemRegistersAgree m (setPC m v) := by
  intro r hr
  exact get_insert_other m _ _ _ (Ne.symm hr.1)

end Crypto.RISCV64.SailPort
