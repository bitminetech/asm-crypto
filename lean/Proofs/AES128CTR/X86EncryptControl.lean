import Proofs.AES128CTR.X86MixLeaf
import Proofs.Poly1305.X86MacFragments

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect immediate)
open Crypto.Keccak256 (byteLength)

def encryptPC (base : Val) (offset : Nat) : Val := base + BitVec.ofNat 64 (encrypt4Offset + offset)

def bitsliceDirectionArgument (displacement : Val) : Instr :=
  ⟨.lea .q .rsi {ripRel := true, disp := displacement}, 7⟩

theorem bitslice_direction_argument_effect (s : Cpu) (displacement : Val) (live : s.ms = none) :
    step (bitsliceDirectionArgument displacement) s =
      { s with regs := s.regs.set .rsi (s.rip + 7#64 + displacement), rip := s.rip + 7#64 } := by
  rw [bitsliceDirectionArgument, step_lea _ _ _ live rfl]
  simp [Ea.offset, Value.writeView_q, BitVec.add_comm]

def forwardBitsliceArgs : List Instr :=
  [move .rbx .rdi, move .rbp .rsi, move .rdi .rbp, bitsliceDirectionArgument 0x11e2#64]
def forwardBitsliceCall : Instr := ⟨.call (.rel 0x6d#64), 5⟩
def startRound : Instr := ⟨.mov .d (.reg .r12) (.imm 1#64), 6⟩
def encryptSboxArgs : List Instr := [move .rdi .rbp]
def encryptSboxCall : Instr := ⟨.call (.rel 0x5cd#64), 5⟩
def encryptMixScalarArgs : List Instr :=
  [move .rdi .rbp, move .rsi .r12, ⟨.shift .shl .q (.reg .rsi) (.imm8 6#8), 4⟩,
   ⟨.bin .add .q (.reg .rsi) (.reg .rbx), 3⟩, ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩,
   ⟨.bin .cmp .q (.reg .r12) (.imm 10#64), 4⟩, ⟨.setcc .ne (.reg .rdx), 3⟩]
def encryptMixLea : List Instr :=
  [⟨.lea .q .rax {ripRel := true, disp := 0x11a0#64}, 7⟩,
    ⟨.lea .q .rdx {base := some .rax, index := some .rdx, scale := .s8}, 4⟩]
def encryptMixArgs : List Instr := encryptMixScalarArgs ++ encryptMixLea
def encryptMixCall : Instr := ⟨.call (.rel 0xea7#64), 5⟩
def encryptRoundLatch : List Instr :=
  [⟨.un .inc .q (.reg .r12), 3⟩, ⟨.bin .cmp .q (.reg .r12) (.imm 10#64), 4⟩,
   ⟨.jcc .be (-55#64), 2⟩]
def inverseBitsliceArgs : List Instr := [move .rdi .rbp, bitsliceDirectionArgument 0x118c#64]
def inverseBitsliceCall : Instr := ⟨.call (.rel 0x0f#64), 5⟩

set_option maxRecDepth 8192 in
theorem encrypt_control_bound :
    byteLength (encrypt4Instructions.take 7) = 0xe ∧
    ((encrypt4Instructions.drop 7).take 5).mapM decodeChunk = some (forwardBitsliceArgs ++ [forwardBitsliceCall]) ∧
    encrypt4Instructions[18]?.bind decodeChunk = some startRound ∧
    ((encrypt4Instructions.drop 19).take 2).mapM decodeChunk = some (encryptSboxArgs ++ [encryptSboxCall]) ∧
    ((encrypt4Instructions.drop 21).take 10).mapM decodeChunk = some (encryptMixArgs ++ [encryptMixCall]) ∧
    ((encrypt4Instructions.drop 31).take 3).mapM decodeChunk = some encryptRoundLatch ∧
    ((encrypt4Instructions.drop 34).take 3).mapM decodeChunk = some (inverseBitsliceArgs ++ [inverseBitsliceCall]) := by
  decide +kernel

theorem encrypt_call_targets :
    BitVec.ofNat 64 encrypt4Offset + (0x1e#64 + 5#64 + 0x6d#64) = BitVec.ofNat 64 bitsliceOffset ∧
    BitVec.ofNat 64 encrypt4Offset + (0x3e#64 + 5#64 + 0x5cd#64) = BitVec.ofNat 64 sboxOffset ∧
    BitVec.ofNat 64 encrypt4Offset + (0x64#64 + 5#64 + 0xea7#64) = BitVec.ofNat 64 mixOffset ∧
    BitVec.ofNat 64 encrypt4Offset + (0x7c#64 + 5#64 + 0x0f#64) = BitVec.ofNat 64 bitsliceOffset := by
  decide +kernel

theorem forward_bitslice_arguments (s : Cpu) (live : s.ms = none) :
    let out := execute forwardBitsliceArgs s
    out.regs.get .rbx = s.regs.get .rdi ∧ out.regs.get .rbp = s.regs.get .rsi ∧
    out.regs.get .rdi = s.regs.get .rsi ∧ out.regs.get .rsi = s.rip + 16#64 + 0x11e2#64 ∧
    (∀ r, r ≠ .rbx → r ≠ .rbp → r ≠ .rdi → r ≠ .rsi → out.regs.get r = s.regs.get r) ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 16#64 := by
  simp only [forwardBitsliceArgs, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rbx .rdi live, move_effect _ .rbp .rsi (by exact live),
    move_effect _ .rdi .rbp (by exact live), bitslice_direction_argument_effect _ _ (by exact live)]
  simp (config := {decide := true}) [Cpu.getReg, Value.writeView, Value.trunc, Size.mask, live, BitVec.add_assoc]
  intro r a b c d
  simp only [Regs.get_set_ne _ _ _ _ (Ne.symm a), Regs.get_set_ne _ _ _ _ (Ne.symm b),
    Regs.get_set_ne _ _ _ _ (Ne.symm c), Regs.get_set_ne _ _ _ _ (Ne.symm d)]

def encryptMixKey (s : Cpu) : Val := s.regs.get .rbx + (s.regs.get .r12 <<< 6)

set_option maxRecDepth 8192 in
theorem encrypt_mix_scalar_arguments (s : Cpu) (live : s.ms = none) :
    let out := execute encryptMixScalarArgs s
    out.regs.get .rdi = s.regs.get .rbp ∧ out.regs.get .rsi = encryptMixKey s ∧
    out.regs.get .rdx = (if s.regs.get .r12 = 10#64 then 0#64 else 1#64) ∧
    (∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → out.regs.get r = s.regs.get r) ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 22#64 := by
  simp only [encryptMixScalarArgs, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rdi .rbp live, move_effect _ .rsi .r12 (by exact live),
    step_shift_reg_nonzero .shl .q .rsi _ (by exact live) (by decide),
    step_add_reg_reg .q .rsi .rbx (by exact live), step_xor_reg_reg .d .rdx .rdx (by exact live),
    step_cmp_reg_imm .q .r12 10#64 (by exact live), step_setcc_reg .ne .rdx (by exact live)]
  have fullMask (v : Val) : v &&& 18446744073709551615#64 = v := by
    change v &&& BitVec.allOnes 64 = _
    exact BitVec.and_allOnes
  have comparison (v : Val) : (v - 10#64 = 0#64) ↔ v = 10#64 := by
    constructor
    · intro equal
      simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using congrArg (· + 10#64) equal
    · rintro rfl
      decide +kernel
  have keyOrder : (s.regs.get .r12 <<< 6) + s.regs.get .rbx = s.regs.get .rbx + (s.regs.get .r12 <<< 6) :=
    BitVec.add_comm _ _
  simp (config := {decide := true}) [Cpu.getReg, Cc.eval, Flags.shiftCount, Flags.addResult, Flags.sub,
    Flags.subResult, Flags.fromResult, Value.isZero, Value.writeView, Value.trunc, Size.mask,
    encryptMixKey, fullMask, comparison, live, BitVec.add_assoc, keyOrder]
  by_cases last : s.regs.get .r12 = 10#64 <;> simp [last]
  all_goals
    intro r a b c
    simp only [Regs.get_set_ne _ _ _ _ (Ne.symm a), Regs.get_set_ne _ _ _ _ (Ne.symm b),
      Regs.get_set_ne _ _ _ _ (Ne.symm c)]

set_option maxRecDepth 8192 in
theorem encrypt_mix_arguments (s : Cpu) (live : s.ms = none) :
    let out := execute encryptMixArgs s
    out.regs.get .rdi = s.regs.get .rbp ∧ out.regs.get .rsi = encryptMixKey s ∧
    out.regs.get .rdx = s.rip + 29#64 + 0x11a0#64 + (if s.regs.get .r12 = 10#64 then 0#64 else 8#64) ∧
    (∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rax → out.regs.get r = s.regs.get r) ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 33#64 := by
  let p := execute encryptMixScalarArgs s
  obtain ⟨data, key, flag, regs, mem, running, pc⟩ := encrypt_mix_scalar_arguments s live
  have shape : execute encryptMixArgs s = execute encryptMixLea p := by
    simp only [encryptMixArgs, execute, List.foldl_append, p]
  dsimp only
  rw [shape]
  unfold encryptMixLea
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [step_lea _ _ _ (show p.ms = none from running) rfl, step_lea _ _ _ (by exact running) rfl]
  simp [Ea.offset, Value.writeView_q, Regs.get_set_same, Regs.get_set_ne, flag, pc, BitVec.add_assoc]
  refine ⟨data, key, ?_, ?_, mem, running, ?_⟩
  · rw [show p.rip = _ from pc, show p.regs.get .rdx = _ from flag]
    by_cases h : s.regs.get .r12 = 10#64 <;> simp [h, Scale.toVal, BitVec.add_assoc]
  · intro r a b c d
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm c), Regs.get_set_ne _ _ _ _ (Ne.symm d)]
    exact regs r a b c
  · rw [show p.rip = _ from pc, BitVec.add_assoc]
    rfl

end Crypto.AES128CTR.X86_64
