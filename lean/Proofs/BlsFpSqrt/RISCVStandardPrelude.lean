import Proofs.BlsFpSqrt.RISCVStandardFragments

namespace Crypto.BlsFpSqrt.RISCV64.Standard

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64
  (Op execute scalar DataGrants Replay dataGrants_append loaded CodeGrants)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.HMACSHA256.RISCV64
  (FrameSlot frameSlots enterCode saveOne allPerm_eq_of_perm)
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

private def spillArea (s : CPU) : Region := regionSlice (frame s) 1008 208

private theorem spill_base (s : CPU) : (spillArea s).base = s.reg 2#5 - 208#64 := by
  change s.reg 2#5 - 1216#64 + 1008#64 = s.reg 2#5 - 208#64
  bv_omega

private theorem frame_aligned {base : Addr} (c : Invocation base) :
    (spillArea c.cpu).base.toNat % 8 = 0 := by
  have align := c.stackAligned
  have fits := c.stackAvailable
  rw [spill_base, BitVec.toNat_sub]
  change ((2 ^ 64 - 208 + (c.cpu.reg 2#5).toNat) % 2 ^ 64) % 8 = 0
  omega

private theorem slot_fits (slot : FrameSlot) (h : slot ∈ frameSlots) :
    96 + 8 * slot.index + 8 ≤ 208 ∧ (96 + 8 * slot.index) % 8 = 0 := by
  have certify : ∀ slot ∈ frameSlots, 96 + 8 * slot.index + 8 ≤ 208 ∧ (96 + 8 * slot.index) % 8 = 0 := by
    decide +kernel
  exact certify slot h

def reserve : Op := scalar (.addi 2 2 (-208#64)) 2
def spill (slot : FrameSlot) : Op := wrapped (saveOne .hkdfExpand slot)

theorem prologue_shape : (enterCode .hkdfExpand).map wrapped = reserve :: frameSlots.map spill := by
  rfl

private theorem spill_sp (slot : FrameSlot) (s : CPU) : ((spill slot).step s).reg 2#5 = s.reg 2#5 := by
  rfl

private theorem spill_access (slot : FrameSlot) (s : CPU) :
    (spill slot).accesses s = [Access.fetch s.pc 2, .write (s.reg 2#5 + BitVec.ofNat 64 (96 + 8 * slot.index)) .double] := by
  rfl

private theorem spill_grants (s : CPU) (slots : List FrameSlot)
    (grant : ∀ slot ∈ slots, (Access.write (s.reg 2#5 + BitVec.ofNat 64 (96 + 8 * slot.index)) .double).permitted s.mem = true) :
    DataGrants (slots.map spill) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons first rest ih =>
    have initial := grant first (List.mem_cons_self)
    have later : ∀ slot ∈ rest,
        (Access.write (((spill first).step s).reg 2#5 + BitVec.ofNat 64 (96 + 8 * slot.index)) .double).permitted
          ((spill first).step s).mem = true := by
      intro slot member
      rw [spill_sp]
      simp only [Access.permitted, Arm64.Memory.canWrite,
        allPerm_eq_of_perm ((spill first).permissions s)] at *
      exact grant slot (List.mem_cons_of_mem _ member)
    exact ⟨by simp [spill_access, initial], ih _ later⟩

private theorem reserve_sp (s : CPU) : (reserve.step s).reg 2#5 = s.reg 2#5 - 208#64 := by
  simp (config := {decide := true}) [reserve, Op.step, scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, BitVec.sub_eq_add_neg]

private theorem enter_grants {base : Addr} (c : Invocation base) : DataGrants (entry ++ [call 0]) c.cpu := by
  rw [entry, List.append_assoc, dataGrants_append, prologue_shape]
  constructor
  · refine ⟨rfl, ?_⟩
    apply spill_grants
    intro slot seen
    have ⟨fits, aligned⟩ := slot_fits slot seen
    have sp : (reserve.step c.cpu).reg 2#5 = (spillArea c.cpu).base := by rw [reserve_sp, spill_base]
    rw [sp]
    have baseAlign := frame_aligned c
    have ptrAlign : ((spillArea c.cpu).base + BitVec.ofNat 64 (96 + 8 * slot.index)).toNat % 8 = 0 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have countFits : 96 + 8 * slot.index < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt countFits]
      omega
    simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq]
    refine ⟨ptrAlign, ?_⟩
    change c.cpu.mem.canWrite ((spillArea c.cpu).base + BitVec.ofNat 64 (96 + 8 * slot.index)) 8 = true
    have span := regionSlice_valid (frame c.cpu) 1008 208 c.frame_valid (by change 1008 + 208 ≤ 1216; decide)
    exact caller_region_write _ _ span
      (fun p h => c.stackWrite p (regionSlice_inside _ _ _ c.frame_valid (by change 1008 + 208 ≤ 1216; decide) p h))
      _ _ fits
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

def powerEntry (base : Addr) (s : CPU) : CPU := entryState base 0 (entered s)

theorem power_prelude {base : Addr} (c : Invocation base) :
    ∃ events, Replay Crypto.BlsFpSqrt.Standard.riscvInstructions base c.cpu (entry ++ [call 0]) events (powerEntry base c.cpu) := by
  have right : CodeGrants Crypto.BlsFpSqrt.Standard.riscvInstructions base c.cpu := by
    have place := c.imagePlacement Image.sqrt
    refine ⟨c.codeAligned, ?_⟩
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro i h
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp place.executable i
      (by change i < Keccak256.byteLength Crypto.BlsFpSqrt.Standard.riscvInstructions + 2; omega)
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨events, path⟩ := wrapper_fragment spans_checked.1 pc (c.image .sqrt) right (enter_grants c)
  have called : execute (entry ++ [call 0]) c.cpu = powerEntry base c.cpu := by
    rw [execute_append]
    have singleton (q : CPU) : execute [call 0] q = (call 0).step q := rfl
    rw [singleton]
    apply call_effect
    rw [show execute entry c.cpu = entered c.cpu from rfl, (prepare c.cpu).pc, c.pc]
    rfl
  exact ⟨events, called ▸ path⟩

end Crypto.BlsFpSqrt.RISCV64.Standard
