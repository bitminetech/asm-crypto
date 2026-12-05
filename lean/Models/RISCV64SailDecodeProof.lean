import Models.RISCV64SailDecode
import Models.RISCV64SailRegisters

namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions

/-- Compressed instructions are enabled on any machine with the profile's MISA. -/
theorem run_currentlyEnabled_zca (s : RegisterMachine)
    (h : s.regs.get? .misa = some 0x800000000014112d) :
    (currentlyEnabled .Ext_Zca).run s = .ok true s := by
  simp [currentlyEnabled, hartSupports, run_bind, run_pure, run_map, run_andM, run_orM,
    Functions.xlen, Functions.not, run_readRegister s .misa _ h] <;> rfl

theorem decodeState_misa : decodeState.regs.get? .misa = some 0x800000000014112d := by
  have hsec : Register.mseccfg ≠ .misa := by decide
  have hpriv : Register.cur_privilege ≠ .misa := by decide
  simp [decodeState, Std.ExtDHashMap.get?_insert, hsec, hpriv]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
/-- Sail decodes the SHA-256 entry as the compressed stack-pointer adjustment.
The decoder reads MISA and preserves the machine state. -/
theorem run_decode_sha256_entry (s : RegisterMachine)
    (h : s.regs.get? .misa = some 0x800000000014112d) :
    (encdec_compressed_backwards 0x7105#16).run s =
      .ok (.Make_instruction_C (.C_ADDI16SP 34)) s := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_bind, run_map, run_pure, run_andM, run_orM,
    show (Functions.xlen == 32) = false from rfl, run_currentlyEnabled_zca s h,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 16384 in
/-- The linked SHA-256 image starts with the same instruction under both decoders. -/
theorem decode_sha256_entry : decodeSHAImage 0 = decodeAt 0 := by
  change (match (encdec_compressed_backwards 0x7105#16).run decodeState with
    | .ok inst _ => some (2, inst)
    | .error _ _ => none).bind shaInstruction = decodeAt 0
  rw [run_decode_sha256_entry decodeState decodeState_misa]
  decide +kernel

private theorem run_currentlyEnabled_pause (s : RegisterMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp [currentlyEnabled, hartSupports, run_pure, run_map, run_andM, run_orM, Functions.xlen, Functions.not]

/-- Machine mode with a zero security configuration disables landing-pad decoding. -/
theorem run_currentlyEnabled_zicfilp (s : RegisterMachine)
    (priv : s.regs.get? .cur_privilege = some .Machine)
    (sec : s.regs.get? .mseccfg = some 0) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s := by
  simp [currentlyEnabled, hartSupports, run_bind, run_pure, run_map, run_andM, run_orM, Functions.xlen,
    Functions.not, run_readRegister s .cur_privilege _ priv, get_xLPE,
    run_readRegister s .mseccfg _ sec] <;> rfl

theorem decodeState_privilege : decodeState.regs.get? .cur_privilege = some .Machine := by
  have h : Register.mseccfg ≠ .cur_privilege := by decide
  simp [decodeState, Std.ExtDHashMap.get?_insert, h]

theorem decodeState_security : decodeState.regs.get? .mseccfg = some 0 := by
  simp [decodeState]

structure DecodeProfile (s : RegisterMachine) : Prop where
  misa : s.regs.get? .misa = some 0x800000000014112d
  privilege : s.regs.get? .cur_privilege = some .Machine
  security : s.regs.get? .mseccfg = some 0

theorem decodeState_profile : DecodeProfile decodeState :=
  ⟨decodeState_misa, decodeState_privilege, decodeState_security⟩

theorem run_currentlyEnabled_mul (s : RegisterMachine)
    (h : s.regs.get? .misa = some 0x800000000014112d) :
    (currentlyEnabled .Ext_M).run s = .ok true s := by
  simp [currentlyEnabled, hartSupports, run_bind, run_pure, run_map, run_andM, run_orM,
    Functions.xlen, Functions.not, run_readRegister s .misa _ h] <;> rfl

theorem run_currentlyEnabled_zmmul (s : RegisterMachine)
    (h : s.regs.get? .misa = some 0x800000000014112d) :
    (currentlyEnabled .Ext_Zmmul).run s = .ok true s := by
  simp [currentlyEnabled, hartSupports, run_bind, run_pure, run_map, run_andM, run_orM,
    Functions.xlen, Functions.not, run_readRegister s .misa _ h] <;> rfl

/-- Sail's byte decoder returns its original AST, preserves the input machine,
and agrees with the legacy decoder on the instruction's width and operands. -/
def SHAImageDecodeAt (s : RegisterMachine) (off : Nat) : Prop :=
  ∃ (bytes : Nat) (ast : instruction) (legacy : Instruction),
    decodeResult s (fun idx => image[idx]!.toBitVec) off codeEnd =
      some (bytes, .ok ast s) ∧
    shaInstruction (bytes, ast) = some legacy ∧ decodeAt off = some legacy

theorem SHAImageDecodeAt.agrees (off : Nat) (h : SHAImageDecodeAt decodeState off) :
    decodeSHAImage off = decodeAt off := by
  obtain ⟨bytes, inst, legacy, hsail, hproject, hlegacy⟩ := h
  simp only [decodeSHAImage, decode, decodeOn, hsail, Option.bind, hlegacy]
  exact hproject

private theorem run_decode_register (word : BitVec 5) (s : RegisterMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem run_decode_mul_op (word : BitVec 3) (s : RegisterMachine) :
    (encdec_mul_op_backwards word).run s =
      if word = 0#3 then .ok ⟨.Low, .Signed, .Signed⟩ s
      else if word = 1#3 then .ok ⟨.High, .Signed, .Signed⟩ s
      else if word = 2#3 then .ok ⟨.High, .Signed, .Unsigned⟩ s
      else if word = 3#3 then .ok ⟨.High, .Unsigned, .Unsigned⟩ s
      else .error (.Assertion "Pattern match failure at unknown location") s := by
  obtain ⟨⟨n, hn⟩⟩ := word
  interval_cases n <;> rfl

theorem decode_zero_reg : zreg = .Regidx 0#5 := rfl

theorem decode_reg_beq (r q : BitVec 5) :
    ((.Regidx r : regidx) == .Regidx q) = (r == q) := rfl

theorem decode_reg_bne (r q : BitVec 5) :
    ((.Regidx r : regidx) != .Regidx q) = (r != q) := rfl

/-- Check one generated certificate against the original decoder and the image's
reference instruction. The kernel infers the AST from the decoder reduction. -/
macro "sail_decode16 " word:term:max " in " s:term:max &" under " profile:term:max
    " as " project:term:max &" agrees " legacy:term : tactic =>
  `(tactic|
    (change ∃ (bytes : Nat) (ast : LeanRV64D.instruction) (op : _),
      some (2, (encdec_compressed_backwards $word).run $s) =
        some (bytes, .ok ast $s) ∧
      $project (bytes, ast) = some op ∧ $legacy = some op
     unfold encdec_compressed_backwards
     simp (config := {decide := true}) [run_map,
       run_andM_pure, run_orM_pure, run_andM, run_orM, run_decode_register,
       decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
       Sail.BitVec.extractLsb, BitVec.extractLsb,
       run_currentlyEnabled_zca $s ($profile).misa] <;> first
       | decide +kernel
       | exact ⟨_, _, _, rfl, rfl, by decide +kernel⟩))

/-- Check a base-width linked instruction under the same runtime CSR profile. -/
macro "sail_decode32 " word:term:max " in " s:term:max &" under " profile:term:max
    " as " project:term:max &" agrees " legacy:term : tactic =>
  `(tactic|
    (change ∃ (bytes : Nat) (ast : LeanRV64D.instruction) (op : _),
      some (4, (encdec_backwards $word).run $s) =
        some (bytes, .ok ast $s) ∧
      $project (bytes, ast) = some op ∧ $legacy = some op
     unfold encdec_backwards
     simp (config := {decide := true}) [run_map,
       run_andM_pure, run_orM_pure, run_andM, run_orM, run_decode_register,
       decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
       Sail.BitVec.extractLsb, BitVec.extractLsb,
       encdec_bop_backwards, encdec_iop_backwards, encdec_uop_backwards, run_decode_mul_op, run_currentlyEnabled_pause,
       run_currentlyEnabled_zicfilp $s ($profile).privilege ($profile).security,
       run_currentlyEnabled_mul $s ($profile).misa, run_currentlyEnabled_zmmul $s ($profile).misa] <;> first
       | decide +kernel
       | exact ⟨_, _, _, rfl, rfl, by decide +kernel⟩))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
/-- Sail decodes the first 32-bit instruction of the linked SHA-256 image as
`ld x5, 8(x10)` and preserves the machine state. -/
theorem run_decode_sha256_first_load (s : RegisterMachine)
    (priv : s.regs.get? .cur_privilege = some .Machine)
    (sec : s.regs.get? .mseccfg = some 0) :
    (encdec_backwards 0x00853283#32).run s =
      .ok (.Make_instruction_L (.LOAD (8, .Regidx 10, .Regidx 5, false, 8))) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, run_map, ↓run_pure,
    run_currentlyEnabled_pause, run_currentlyEnabled_zicfilp s priv sec, if_false, if_true]
  rfl

set_option maxRecDepth 16384 in
/-- The linked SHA-256 image's first 32-bit instruction agrees under both decoders. -/
theorem decode_sha256_first_load : decodeSHAImage 0x12 = decodeAt 0x12 := by
  change (match (encdec_backwards 0x00853283#32).run decodeState with
    | .ok inst _ => some (4, inst)
    | .error _ _ => none).bind shaInstruction = decodeAt 0x12
  rw [run_decode_sha256_first_load decodeState decodeState_privilege decodeState_security]
  decide +kernel

end Crypto.RISCV64.SailPort
