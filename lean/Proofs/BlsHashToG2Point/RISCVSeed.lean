import Proofs.RISCV64.SailScheduling
import Proofs.BlsHashToG2Point.RISCVClearRun

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open LeanRV64D
open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.RISCV64.SailPort

set_option maxHeartbeats 3300000

/-- A serial witness for the cofactor routine can start at any incoming
    scalar register file. The separate scheduled proof uses the live board. -/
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

private theorem get_insert_other
    (m : RegisterMachine) (a b : Register) (v : RegisterType a) (h : a ≠ b) :
    (m.regs.insert a v).get? b = m.regs.get? b := by
  rw [Std.ExtDHashMap.get?_insert]
  simp [h]


private theorem read_key (m : Machine) (r : Reg) :
    readGpr m r = if r = 0 then some 0 else (m.regs.get? (gpr r).val).map (cast (gpr r).property) := by
  refine forall_reg (P := fun r => readGpr m r =
    if r = 0 then some 0 else (m.regs.get? (gpr r).val).map (cast (gpr r).property)) ?_ r
  intro n hn
  interval_cases n <;> rfl

private theorem write_key (m : Machine) (r : Reg) (v : Addr) :
    writeGpr m r v = if r = 0 then m else
    { m with regs := m.regs.insert (gpr r).val (cast (gpr r).property.symm v) } := by
  refine forall_reg (P := fun r => writeGpr m r v =
    if r = 0 then m else {m with regs := m.regs.insert (gpr r).val (cast (gpr r).property.symm v)}) ?_ r
  intro n hn
  interval_cases n <;> rfl

theorem seed_prefix (s : CPU) (n : Nat) (bound : n ≤ 32) :
    ∃ m : Machine, ScalarBoard m ∧ ∀ r : Reg, r.toNat < n → readGpr m r = some (s.reg r) := by
  induction n with
  | zero => exact ⟨scalarBoardState,scalarBoardState_board,fun _ h => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨m,board,ready⟩ := ih (by omega)
    let d := BitVec.ofNat 5 n
    have dn : d.toNat = n := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^5)]
    refine ⟨writeGpr m d (s.reg d),board.of_system (.writeGpr _ _ _),?_⟩
    intro r small
    by_cases zero : r = 0
    · subst r
      rw [readGpr_zero,Crypto.RISCV64.reg_zero]
    by_cases same : r = d
    · subst d
      rw [← same,read_key,write_key,if_neg zero,if_neg zero]
      simp
    have notN : r.toNat ≠ n := fun h => same (BitVec.eq_of_toNat_eq (h.trans dn.symm))
    have prev := ready r (by omega)
    have nz : d ≠ 0 := by
      intro z
      rw [z] at dn
      change 0 = n at dn
      omega
    have off : (gpr d).val ≠ (gpr r).val := fun eq => same (gpr_injective eq).symm
    rw [read_key,write_key,if_neg nz,get_insert_other m _ _ _ off,← read_key]
    exact prev

theorem seed (s : CPU) : ∃ m, ScalarBoard m ∧ StateAgrees m s := by
  obtain ⟨m,board,regs⟩ := seed_prefix s 32 (by decide)
  let start := setPC m s.pc
  have pc : ScalarBoard start := board.of_system (.setPC _ _)
  refine ⟨resumeRAM start s.mem,pc.replaceRAM _,⟨⟨Std.ExtDHashMap.get?_insert_self,?_⟩,resumeRAM_agrees _ _⟩⟩
  intro r
  change readGpr (setPC m s.pc) r = _
  rw [read_key, setPC, get_insert_other _ _ _ _ (Ne.symm (gpr_ne_pc r)), ← read_key]
  exact regs r r.isLt

#print axioms seed_prefix
#print axioms seed

end Crypto.BlsHashToG2Point.RISCV64.Stages
