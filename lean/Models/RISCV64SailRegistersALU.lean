import Models.RISCV64Sail
import Models.RISCV64SailRegisters

/-! Successful execution effects for the scalar integer instruction forms.
The operands and results are stated using the same bit-vector operations as the
symbolic CPU, while each executable side is the corresponding Sail function. -/

namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

local macro "runAlu " h:term : tactic =>
  `(tactic| simp [run_bind, run_pure, run_map, SailME.run, PreSail.PreSailME.run, liftM, lift_sail,
    ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, ExceptT.run_map,
    run_readGpr _ _ $h, run_writeGpr, run_writeGpr_xlen, RETIRE_SUCCESS,
    sign_extend, Sail.BitVec.signExtend, get_arch_pc, run_readRegister _ .PC _ ($h).pc])

private theorem setWidth_bool (b : Bool) :
    (bool_bit_forwards b).setWidth 64 = if b then 1 else 0 := by
  cases b <;> rfl

theorem run_RTYPE (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (d x y : Reg) (op : rop) :
    let a := s.reg x
    let b := s.reg y
    let value : Addr :=
      match op with
      | .ADD => a + b
      | .SUB => a - b
      | .AND => a &&& b
      | .OR => a ||| b
      | .XOR => a ^^^ b
      | .SLT => if a.toInt < b.toInt then 1 else 0
      | .SLTU => if a.toNat < b.toNat then 1 else 0
      | .SLL => a <<< (b.setWidth 6).toNat
      | .SRL => a >>> (b.setWidth 6).toNat
      | .SRA => a.sshiftRight (b.setWidth 6).toNat
    (execute_RTYPE (.Regidx y) (.Regidx x) (.Regidx d) op).run m =
      .ok (.Retire_Success ()) (writeGpr m d value) := by
  cases op <;> unfold execute_RTYPE <;> runAlu h
  all_goals
    simp [zopz0zI_s, zopz0zI_u, Sail.BitVec.toNatInt, bool_to_bit, zero_extend,
      Sail.BitVec.zeroExtend, setWidth_bool, shift_bits_right_arith, Sail.BitVec.extractLsb,
      Sail.shift_bits_left, Sail.shift_bits_right]
    <;> rfl

theorem run_RTYPEW (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (d x y : Reg) (op : ropw) :
    let a := (s.reg x).setWidth 32
    let b := (s.reg y).setWidth 32
    let value : Word :=
      match op with
      | .ADDW => a + b
      | .SUBW => a - b
      | .SLLW => a <<< (b.setWidth 5).toNat
      | .SRLW => a >>> (b.setWidth 5).toNat
      | .SRAW => a.sshiftRight (b.setWidth 5).toNat
    (execute_RTYPEW (.Regidx y) (.Regidx x) (.Regidx d) op).run m =
      .ok (.Retire_Success ()) (writeGpr m d (value.signExtend 64)) := by
  cases op <;> unfold execute_RTYPEW <;> runAlu h
  all_goals
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
      Sail.shift_bits_left, Sail.shift_bits_right, shift_bits_right_arith,
      Sail.BitVec.toNatInt, BitVec.toNat_setWidth] <;> rfl

theorem run_ITYPE (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (d x : Reg) (imm : BitVec 12) (op : iop) :
    let a := s.reg x
    let b := imm.signExtend 64
    let value : Addr :=
      match op with
      | .ADDI => a + b
      | .ANDI => a &&& b
      | .ORI => a ||| b
      | .XORI => a ^^^ b
      | .SLTI => if a.toInt < b.toInt then 1 else 0
      | .SLTIU => if a.toNat < b.toNat then 1 else 0
    (execute_ITYPE imm (.Regidx x) (.Regidx d) op).run m =
      .ok (.Retire_Success ()) (writeGpr m d value) := by
  cases op <;> unfold execute_ITYPE <;> runAlu h
  all_goals
    simp [zopz0zI_s, zopz0zI_u, Sail.BitVec.toNatInt, bool_to_bit, zero_extend,
      Sail.BitVec.zeroExtend, setWidth_bool]

theorem run_SHIFTIOP (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (d x : Reg) (count : BitVec 6) (op : sop) :
    let a := s.reg x
    let value : Addr :=
      match op with
      | .SLLI => a <<< count.toNat
      | .SRLI => a >>> count.toNat
      | .SRAI => a.sshiftRight count.toNat
    (execute_SHIFTIOP count (.Regidx x) (.Regidx d) op).run m =
      .ok (.Retire_Success ()) (writeGpr m d value) := by
  cases op <;> unfold execute_SHIFTIOP <;> runAlu h
  all_goals
    simp [Sail.shift_bits_left, Sail.shift_bits_right, shift_bits_right_arith,
      Sail.BitVec.extractLsb, BitVec.extractLsb, LeanRV64D.Functions.log2_xlen]; rfl

theorem run_SHIFTIWOP (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (d x : Reg) (count : BitVec 5) (op : sopw) :
    let a := (s.reg x).setWidth 32
    let value : Word :=
      match op with
      | .SLLIW => a <<< count.toNat
      | .SRLIW => a >>> count.toNat
      | .SRAIW => a.sshiftRight count.toNat
    (execute_SHIFTIWOP count (.Regidx x) (.Regidx d) op).run m =
      .ok (.Retire_Success ()) (writeGpr m d (value.signExtend 64)) := by
  cases op <;> unfold execute_SHIFTIWOP <;> runAlu h <;> rfl

theorem run_UTYPE (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (d : Reg) (imm : BitVec 20) (op : uop) :
    let b := (imm ++ (0 : BitVec 12)).signExtend 64
    let value : Addr := match op with
      | .LUI => b
      | .AUIPC => s.pc + b
    (execute_UTYPE imm (.Regidx d) op).run m =
      .ok (.Retire_Success ()) (writeGpr m d value) := by
  cases op <;> unfold execute_UTYPE <;> runAlu h

theorem run_ADDIW (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (d x : Reg) (imm : BitVec 12) :
    (execute_ADDIW imm (.Regidx x) (.Regidx d)).run m = .ok (.Retire_Success ())
      (writeGpr m d (((s.reg x).setWidth 32 + imm.signExtend 32).signExtend 64)) := by
  have hExtend : (imm.signExtend 64).setWidth 32 = imm.signExtend 32 := by
    ext i hi
    simp [BitVec.getElem_signExtend, show i < 64 by omega]
  unfold execute_ADDIW
  runAlu h
  have hLow : Sail.BitVec.extractLsb (s.reg x + imm.signExtend 64) 31 0 =
      (s.reg x + imm.signExtend 64).setWidth 32 := by
    ext i hi
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
  simp only [Except.map, run_pure, hLow, BitVec.setWidth_add _ _ (by decide : 32 ≤ 64), hExtend]

private theorem extract_low_product (p : Int) :
    (BitVec.ofInt 129 p).extractLsb' 0 64 = BitVec.ofInt 64 p := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofInt]
  have hnonneg : 0 ≤ p % (2 ^ 129 : Nat) := Int.emod_nonneg _ (by decide)
  have hh : (p % (2 ^ 129 : Nat) % (2 ^ 64 : Nat)).toNat =
      (p % (2 ^ 129 : Nat)).toNat % 2 ^ 64 :=
    Int.toNat_emod hnonneg (Int.natCast_nonneg _)
  rw [← hh]
  exact congrArg Int.toNat (Int.emod_emod_of_dvd p (by decide))

private theorem mul_low (a b : Addr) :
    mult_to_bits_half (l := 64) .Signed .Signed a b .Low =
      BitVec.ofNat 64 (a.toNat * b.toNat) := by
  let p := a.toInt * b.toInt
  change (((BitVec.ofInt 129 p).extractLsb' 0 128).extractLsb' 0 64).setWidth 64 = _
  rw [BitVec.setWidth_eq, BitVec.extractLsb'_extractLsb'_of_le (by decide)]
  dsimp only [p]
  rw [extract_low_product, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  rfl

private theorem mul_high (a b : Addr) :
    mult_to_bits_half (l := 64) .Unsigned .Unsigned a b .High =
      BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64) := by
  let p := Int.ofNat a.toNat * Int.ofNat b.toNat
  change (((BitVec.ofInt 129 p).extractLsb' 0 128).extractLsb' 64 64).setWidth 64 = _
  rw [BitVec.setWidth_eq, BitVec.extractLsb'_extractLsb'_of_le (by decide)]
  dsimp only [p]
  rw [show Int.ofNat a.toNat * Int.ofNat b.toNat = Int.ofNat (a.toNat * b.toNat) by rfl]
  apply BitVec.eq_of_toNat_eq
  have hb : a.toNat * b.toNat < 2 ^ 128 := BitVec.toNat_mul_toNat_lt
  have hb' : a.toNat * b.toNat < 2 ^ 129 := by omega
  simp only [Int.ofNat_eq_natCast, BitVec.ofInt_natCast, BitVec.extractLsb'_toNat,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hb']

theorem run_MUL (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (d x y : Reg) (high : Bool) :
    let op : mul_op :=
      if high then ⟨.High, .Unsigned, .Unsigned⟩ else ⟨.Low, .Signed, .Signed⟩
    let product := (s.reg x).toNat * (s.reg y).toNat
    let value := BitVec.ofNat 64 (if high then product / 2 ^ 64 else product)
    (execute_MUL (.Regidx y) (.Regidx x) (.Regidx d) op).run m =
      .ok (.Retire_Success ()) (writeGpr m d value) := by
  cases high <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  all_goals
    unfold execute_MUL
    runAlu h
    first
    | exact congrArg (writeGpr m d) (mul_low (s.reg x) (s.reg y))
    | exact congrArg (writeGpr m d) (mul_high (s.reg x) (s.reg y))

end Crypto.RISCV64.SailPort
