import Proofs.Ed25519PublicKey.RISCV64ExpandPrefixAdmission
import Proofs.Ed25519PublicKey.RISCV64CallerText
import Proofs.Ed25519PublicKey.RISCV64ReboundRootOpen

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width Instruction)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.ARM64.Imported (allPerm_true_iff)

structure ReboundCallerExpandMemory (s : CPU) : Prop where
  entry : PublicKeyEntryMemory s
  text : CallerText Ed25519PublicKeyImage.RISCV64.expand (s.pc + 880#64) 138 s
  seedAlign : (s.reg 10#5).toNat % 8 = 0
  seedRead : ∀ i < 32, s.mem.canRead (s.reg 10#5 + BitVec.ofNat 64 i) 1 = true
  seedRAM : RAMWindow (s.reg 10#5) 32

private theorem reboundExpandPC (s : CPU) :
    (execute publicKeyExpandCall s).pc = s.pc + 852#64 := by
  simp (config := {decide := true}) [execute, publicKeyExpandCall, Crypto.Poly1305.RISCV64.scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

theorem reboundExpandEntry_pc (s : CPU) : (publicKeyExpandEntry s).pc = s.pc + 880#64 := by
  change (execute publicKeyExpandCall (publicKeySaved s)).pc = _
  rw [reboundExpandPC, show (publicKeySaved s).pc = s.pc + 28#64 from (caller_enter_execution s 192).2.1,
    BitVec.add_assoc]
  rfl

private theorem rootExpandStack0 (s : CPU) : (execute publicKeyExpandCall s).reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [execute, publicKeyExpandCall, Crypto.Poly1305.RISCV64.scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.reg, CPU.put, CPU.advance]

theorem reboundExpandEntry_stack (s : CPU) : (publicKeyExpandEntry s).reg 2#5 = reservedStack s 192 := by
  change (execute publicKeyExpandCall (publicKeySaved s)).reg 2#5 = _
  rw [rootExpandStack0, CPU.reg, show (publicKeySaved s).regs = _ from (caller_enter_execution s 192).1]
  change (s.put 2#5 (reservedStack s 192)).reg 2#5 = reservedStack s 192
  simp (config := {decide := true}) [Crypto.RISCV64.reg_put]

private theorem rootExpandSeed0 (s : CPU) : (execute publicKeyExpandCall s).reg 11#5 = s.reg 10#5 := by
  simp (config := {decide := true}) [execute, publicKeyExpandCall, Crypto.Poly1305.RISCV64.scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.reg, CPU.put, CPU.advance]

theorem reboundExpandEntry_seed (s : CPU) : (publicKeyExpandEntry s).reg 11#5 = s.reg 10#5 := by
  change (execute publicKeyExpandCall (publicKeySaved s)).reg 11#5 = _
  rw [rootExpandSeed0, CPU.reg, show (publicKeySaved s).regs = _ from (caller_enter_execution s 192).1]
  change (s.put 2#5 (reservedStack s 192)).reg 10#5 = s.reg 10#5
  simp (config := {decide := true}) [Crypto.RISCV64.reg_put]

theorem reboundExpandEntry_frame (s : CPU) :
    reservedStack (publicKeyExpandEntry s) 64 = (s.reg 2#5 - 1664#64) + 1184#64 := by
  unfold reservedStack
  have stack := reboundExpandEntry_stack s
  rw [stack, reservedStack, BitVec.sub_sub]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem reboundExpandEntry_exec (s : CPU) : publicKeyExpandEntry s =
    execute (publicKeySaveCode ++ publicKeyExpandCall) s := by
  rw [execute_append]
  rfl

private theorem readableSpan (m : Arm64.Memory) (p : Addr) (n off w : Nat)
    (permit : ∀ i < n, m.canRead (p + BitVec.ofNat 64 i) 1 = true) (fit : off + w ≤ n) :
    m.canRead (p + BitVec.ofNat 64 off) w = true := by
  apply Crypto.ARM64.Imported.caller_read_of_bytes
  intro j h
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact permit (off + j) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem reboundExpandPrefix_fromCaller (s : CPU) (c : ReboundCallerExpandMemory s) :
    ExpandPrefixAdmission (publicKeyExpandEntry s) := by
  let e := publicKeyExpandEntry s
  have pc : e.pc = s.pc + 880#64 := reboundExpandEntry_pc s
  have alignment : e.pc.toNat % 2 = 0 := by
    rw [pc]
    exact forwardEven _ _ c.entry.pcEven (by decide)
  have code := callerText_atExpandEntry c.entry c.text
  have text : CallerText Ed25519PublicKeyImage.RISCV64.expand e.pc 138 e := pc.symm ▸ code
  refine ⟨alignment, text, ?_⟩
  have frame : reservedStack e 64 = (s.reg 2#5 - 1664#64) + 1184#64 := reboundExpandEntry_frame s
  have frameAlignment : (reservedStack e 64).toNat % 8 = 0 := by
    rw [frame]
    apply aligned_add
    · rw [BitVec.toNat_sub]
      have h := c.entry.stackAligned
      change (2^64 - 1664 + (s.reg 2#5).toNat) % 2^64 % 8 = 0
      omega
    · decide
  have seed : e.reg 11#5 = s.reg 10#5 := reboundExpandEntry_seed s
  refine ⟨?_, ?_, ?_, seed.symm ▸ c.seedRAM⟩
  · intro off small aligned
    simp only [Access.permitted, Width.bytes, beq_iff_eq, Bool.and_eq_true]
    have delta : (BitVec.ofNat 64 off).toNat % 8 = 0 := by
      have value : (BitVec.ofNat 64 off).toNat = off := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simpa only [value] using aligned
    refine ⟨aligned_add _ _ frameAlignment delta, ?_⟩
    rw [frame, BitVec.add_assoc, ← BitVec.ofNat_add, show (publicKeyExpandEntry s).mem = _ from congrArg CPU.mem (reboundExpandEntry_exec s),
      (execute_grants (publicKeySaveCode ++ publicKeyExpandCall) s _ 8).1]
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j within
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp c.entry.stackWrite _ (by omega)
  · rw [frame]
    exact c.entry.stackRAM.offset (k := 1184) (size := 176) (by decide) (by decide)
  · intro off small aligned
    simp only [Access.permitted, Width.bytes, beq_iff_eq, Bool.and_eq_true]
    rw [seed]
    have delta : (BitVec.ofNat 64 off).toNat % 8 = 0 := by
      have value : (BitVec.ofNat 64 off).toNat = off := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simpa only [value] using aligned
    refine ⟨aligned_add _ _ c.seedAlign delta, ?_⟩
    rw [show e.mem = (execute (publicKeySaveCode ++ publicKeyExpandCall) s).mem from
      congrArg CPU.mem (reboundExpandEntry_exec s)]
    exact (execute_grants (publicKeySaveCode ++ publicKeyExpandCall) s _ 8).2
      (readableSpan s.mem _ 32 off 8 c.seedRead (by omega))

def reboundExpandPrefix_placement (s : CPU) (c : ReboundCallerExpandMemory s) : ExpandSetupPlacement (publicKeyExpandEntry s) :=
  expandSetup_fromCaller (publicKeyExpandEntry s) (reboundExpandPrefix_fromCaller s c)

end Crypto.Ed25519.PublicKey.RISCV64
