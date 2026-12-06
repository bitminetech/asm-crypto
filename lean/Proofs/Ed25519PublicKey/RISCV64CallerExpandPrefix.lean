import Proofs.Ed25519PublicKey.RISCV64ExpandPrefixAdmission
import Proofs.Ed25519PublicKey.RISCV64CallerArgumentGeometry
import Proofs.Ed25519PublicKey.RISCV64PublicKeyCursors

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.ARM64.Imported (allPerm_true_iff)

structure CallerExpandMemory (s : CPU) : Prop where
  entry : PublicKeyEntryMemory s
  text : CallerText Ed25519PublicKeyImage.RISCV64.expand (s.pc + 880#64) 138 s
  seedAlign : (s.reg 10#5).toNat % 8 = 0
  seedRead : ∀ i < 32, s.mem.canRead (s.reg 10#5 + BitVec.ofNat 64 i) 1 = true
  seedRAM : RAMWindow (s.reg 10#5) 32

private theorem expandEntry_pc (s : CPU) : (publicKeyExpandEntry s).pc = s.pc + 880#64 := by
  rw [(top_expand s).1,
    show (publicKeySaved s).pc = s.pc + 28#64 from (caller_enter_execution s 192).2.1, BitVec.add_assoc]
  rfl

theorem expandEntry_frame (s : CPU) :
    reservedStack (publicKeyExpandEntry s) 64 = (s.reg 2#5 - 1664#64) + 1184#64 := by
  unfold reservedStack
  have stack := publicKeyExpand_entryStack s
  rw [stack, reservedStack, BitVec.sub_sub]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem expandEntry_exec (s : CPU) : publicKeyExpandEntry s =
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
theorem publicKeyExpandPrefix_fromCaller (s : CPU) (c : CallerExpandMemory s) :
    ExpandPrefixAdmission (publicKeyExpandEntry s) := by
  let e := publicKeyExpandEntry s
  have pc : e.pc = s.pc + 880#64 := expandEntry_pc s
  have alignment : e.pc.toNat % 2 = 0 := by
    rw [pc]
    exact evenPlus _ _ c.entry.pcEven (by decide)
  have code := callerText_atExpandEntry c.entry c.text
  have text : CallerText Ed25519PublicKeyImage.RISCV64.expand e.pc 138 e := pc.symm ▸ code
  refine ⟨alignment, text, ?_⟩
  have frame : reservedStack e 64 = (s.reg 2#5 - 1664#64) + 1184#64 := expandEntry_frame s
  have frameAlignment : (reservedStack e 64).toNat % 8 = 0 := by
    rw [frame]
    apply aligned_add
    · rw [BitVec.toNat_sub]
      have h := c.entry.stackAligned
      change (2^64 - 1664 + (s.reg 2#5).toNat) % 2^64 % 8 = 0
      omega
    · decide
  have seed : e.reg 11#5 = s.reg 10#5 := (publicKeyExpand_callArgs s).2.2
  refine ⟨?_, ?_, ?_, seed.symm ▸ c.seedRAM⟩
  · intro off small aligned
    simp only [Access.permitted, Width.bytes, beq_iff_eq, Bool.and_eq_true]
    have delta : (BitVec.ofNat 64 off).toNat % 8 = 0 := by
      have value : (BitVec.ofNat 64 off).toNat = off := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simpa only [value] using aligned
    refine ⟨aligned_add _ _ frameAlignment delta, ?_⟩
    rw [frame, BitVec.add_assoc, ← BitVec.ofNat_add, show (publicKeyExpandEntry s).mem = _ from congrArg CPU.mem (expandEntry_exec s),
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
      congrArg CPU.mem (expandEntry_exec s)]
    exact (execute_grants (publicKeySaveCode ++ publicKeyExpandCall) s _ 8).2
      (readableSpan s.mem _ 32 off 8 c.seedRead (by omega))

def publicKeyExpandPrefix_placement (s : CPU) (c : CallerExpandMemory s) : ExpandSetupPlacement (publicKeyExpandEntry s) :=
  expandSetup_fromCaller (publicKeyExpandEntry s) (publicKeyExpandPrefix_fromCaller s c)

end Crypto.Ed25519.PublicKey.RISCV64
