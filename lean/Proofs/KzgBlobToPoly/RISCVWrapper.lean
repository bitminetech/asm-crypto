import Proofs.KzgBlobToPoly.RISCVParserEntry
import Proofs.KzgBlobToPoly.RISCVControl
import Proofs.Poly1305.RISCV64TraceFlow
import Proofs.ModularAdd.RISCVAccess

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Width reg_put reg_advance pc_advance)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants loaded DataGrants checkFragment
  observations fragment_replay dataGrants_append)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice regionSlice_valid regionSlice_inside stackRegion_aligned)
open Crypto.HMACSHA256.RISCV64 (enteredFrame enteredFrame_pc enteredFrame_reg enteredFrame_sp)
open Crypto.ARM64.Imported (caller_region_write caller_region_read caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_canRead)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_outside enteredFrame_memory enterCode)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows)
open Crypto.Kzg.FrFromDigest.RISCV64 (phase_grants)

structure Cursor {base : Addr} (c : Invocation base) (s : CPU) (i : Nat) : Prop where
  pc : s.pc = base + 36#64
  stack : s.reg 2#5 = c.cpu.reg 2#5 - 112#64
  output : s.reg 19#5 = c.cpu.reg 12#5
  input : s.reg 18#5 = c.cpu.reg 10#5
  count : s.reg 9#5 = BitVec.ofNat 64 c.n
  index : s.reg 20#5 = BitVec.ofNat 64 i

theorem saved_slice (s : CPU) : regionSlice (stackArea s) 224 112 = savedArea s :=
  stackRegion_slice _ _ _ _ (by decide)

theorem saved_valid {base : Addr} (c : Invocation base) : (savedArea c.cpu).Valid := by
  rw [← saved_slice]
  exact regionSlice_valid _ _ _ c.stack_valid (by change 224 + 112 ≤ 336; decide)

theorem saved_inside {base : Addr} (c : Invocation base) (p : Addr) (held : (savedArea c.cpu).Contains p) :
    (stackArea c.cpu).Contains p := by
  rw [← saved_slice] at held
  exact regionSlice_inside _ _ _ c.stack_valid (by change 224 + 112 ≤ 336; decide) p held

theorem initialized {base : Addr} (c : Invocation base) : Cursor c (entered c.cpu) 0 := by
  let t := enteredFrame .key c.cpu
  have slot (r : Reg) (other : r ≠ 2#5) := enteredFrame_reg .key c.cpu r other
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change t.pc + 8#64 = _
    rw [enteredFrame_pc, c.pc, BitVec.add_assoc]
    rfl
  · change (((((t.put 19#5 _).put 18#5 _).put 9#5 _).put 20#5 _).advance 8).reg 2#5 = _
    simpa only [reg_advance, reg_put, if_neg (by decide : (2#5 : Reg) ≠ 20#5),
      if_neg (by decide : (2#5 : Reg) ≠ 19#5), if_neg (by decide : (2#5 : Reg) ≠ 18#5),
      if_neg (by decide : (2#5 : Reg) ≠ 9#5), if_neg (by decide : (2#5 : Reg) ≠ 0#5)] using
        enteredFrame_sp .key c.cpu
  · unfold entered copiedArgs
    simpa (config := {decide := true}) only [reg_advance, reg_put, if_true, if_false] using slot 12#5 (by decide)
  · unfold entered copiedArgs
    simpa (config := {decide := true}) only [reg_advance, reg_put, if_true, if_false] using slot 10#5 (by decide)
  · have stable : countWord t = countWord c.cpu := by
      unfold countWord countArea
      change t.mem.read64 (t.reg 11#5) = c.cpu.mem.read64 (c.cpu.reg 11#5)
      rw [slot 11#5 (by decide)]
      apply read64_eq_of_cells
      intro i
      have off := caller_region_contains_offset _ c.countValid i.val i.isLt
      have separate : ¬(savedArea c.cpu).Contains ((countArea c.cpu).base + BitVec.ofNat 64 i.val) :=
        fun hit => c.separated _ (.inr (.inr (.inr (.inr off)))) (.inl (saved_inside c _ hit))
      have delta := caller_outside_delta _ (saved_valid c) _ separate
      apply enteredFrame_outside .key c.cpu
      simpa [countArea, savedArea, Crypto.HMACSHA256.RISCV64.HmacRoutine.frameSize,
        Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset] using
        Nat.le_trans (by decide : 104 ≤ 112) delta
    unfold entered copiedArgs
    simpa (config := {decide := true}) only [reg_advance, reg_put, if_true, if_false] using
      stable.trans c.count
  · simp (config := {decide := true}) [entered, copiedArgs, reg_advance, reg_put]

theorem saved_aligned {base : Addr} (c : Invocation base) : (savedArea c.cpu).base.toNat % 8 = 0 := by
  have aligned := stackRegion_aligned (c.cpu.reg 2#5) 112 c.stackAlign (by decide)
    (by have := c.stackRoom; omega)
  change (savedArea c.cpu).base.toNat % 16 = 0 at aligned
  omega

private theorem aligned_addr (p : Addr) (offset : Nat) (baseAlign : p.toNat % 8 = 0)
    (align : offset % 8 = 0) : (p + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  rw [Nat.add_mod, baseAlign]
  simpa only [Nat.zero_add, Nat.mod_mod, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)] using align

theorem read_window (s : CPU) (r : Region) (extent : r.Valid) (aligned : r.base.toNat % 8 = 0)
    (allows : ∀ p, r.Contains p → s.mem.canRead p 1 = true)
    (off : Nat) (word : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.read (r.base + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  exact ⟨aligned_addr _ _ aligned word, caller_region_read _ _ extent allows _ _ fits⟩

private theorem write_window (s : CPU) (r : Region) (extent : r.Valid) (aligned : r.base.toNat % 8 = 0)
    (allows : ∀ p, r.Contains p → s.mem.canWrite p 1 = true)
    (off : Nat) (word : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.write (r.base + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  exact ⟨aligned_addr _ _ aligned word, caller_region_write _ _ extent allows _ _ fits⟩

set_option maxRecDepth 8192 in
theorem entry_grants {base : Addr} (c : Invocation base) : DataGrants enter c.cpu := by
  let reserve := scalar (.addi 2 2 (-112#64)) 2
  have h : enter = [reserve] ++ storeSlots ++ entryArgs := rfl
  have windows : SizedWindows 112 [] [2#5] (reserve.step c.cpu) := by
    refine ⟨by simp, ?_⟩
    intro reg inListed off alignment fits
    have which : reg = 2#5 := by simpa using inListed
    subst reg
    have sp : (reserve.step c.cpu).reg 2#5 = (savedArea c.cpu).base := by
      change ((c.cpu.advance 2).put 2#5 (c.cpu.reg 2#5 + (-112#64))).reg 2#5 = _
      have putSP (u : CPU) (value : Addr) : (u.put 2#5 value).reg 2#5 = value := by rw [reg_put]; rfl
      rw [putSP]
      change c.cpu.reg 2#5 + (-112#64) = c.cpu.reg 2#5 - 112#64
      rw [BitVec.sub_eq_add_neg]
    rw [sp]
    exact write_window c.cpu (savedArea c.cpu) (saved_valid c) (saved_aligned c)
      (fun p held => c.stackWrite p (saved_inside c p held)) off alignment fits
  have stores := phase_grants (ops := storeSlots) windows (by decide +kernel)
  rw [h, dataGrants_append, dataGrants_append]
  refine ⟨⟨⟨rfl, trivial⟩, stores⟩, ?_⟩
  have frame : [reserve] ++ storeSlots = promote (enterCode .key) := by decide +kernel
  rw [frame, frame_effect]
  refine ⟨rfl, rfl, ?_, rfl, trivial⟩
  let t := enteredFrame .key c.cpu
  have ptr : t.reg 11#5 = c.cpu.reg 11#5 := enteredFrame_reg .key c.cpu _ (by decide)
  have canRead : c.cpu.mem.canRead (c.cpu.reg 11#5) 8 = true := by
    simpa [countArea] using caller_region_read _ _ c.countValid c.countRead 0 8 (by change 8 ≤ 8; decide)
  have afterRead : t.mem.canRead (c.cpu.reg 11#5) 8 = true := by
    rw [show t.mem = _ from enteredFrame_memory .key c.cpu, writeWords_canRead]
    exact canRead
  change (Access.read (((move 18 10).step ((move 19 12).step t)).reg 11#5 + 0#64) .double).permitted
    ((move 18 10).step ((move 19 12).step t)).mem && true = true
  have arg : ((move 18 10).step ((move 19 12).step t)).reg 11#5 = c.cpu.reg 11#5 := by
    simpa (config := {decide := true}) [move, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, reg_put, reg_advance] using ptr
  rw [arg, BitVec.add_zero]
  have aligned := c.countAlign
  change (c.cpu.reg 11#5).toNat % 8 = 0 at aligned
  simp [Access.permitted, Width.bytes, aligned]
  exact afterRead

theorem entry_path {base : Addr} (c : Invocation base) :
    Path base c.cpu (observations enter c.cpu) (entered c.cpu) := by
  have site : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨events, replay⟩ := fragment_replay fragments_checked.1 site
    (c.images .wrapper) (c.code_rights .wrapper) (entry_grants c)
  have ran := Path.single .wrapper replay
  rw [replay.observations_eq, enter_effect] at ran
  exact ran

end Crypto.Kzg.BlobToPoly.RISCV64
