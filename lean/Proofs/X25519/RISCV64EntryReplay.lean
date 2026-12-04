import Proofs.X25519.RISCV64Invocation
import Proofs.X25519.RISCV64EntryMemory
import Proofs.X25519.RISCV64TopOperands
import Proofs.X25519.RISCV64FieldReplay
import Proofs.RISCV64.RegionPermissions

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access InRegion)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.AES128CTR.RISCV64 (DataOperand)

def allocate : Op := scalar (.addi 2 2 (-624#64)) 4
theorem allocate_stack (s : CPU) : (allocate.step s).reg 2#5 = s.reg 2#5 + (-624#64) := by
  have effect : allocate.step s = (s.advance 4).put 2#5 (s.reg 2#5 + (-624#64)) := rfl
  rw [effect, Crypto.RISCV64.reg_put, if_neg (by decide : (2#5 : Reg) ≠ 0), if_pos rfl]

def saveCode : List Op := savedRegs.zipIdx.map saveSlot

def entered (s : CPU) : CPU := run prologue s

theorem entered_frame (s : CPU) : FrameEntry s (entered s) := save_frame s

def fullInput (s : CPU) : CPU := readyInput (entered s)

theorem Invocation.local_region {base : Addr} (c : Invocation base) :
    inverseArea ((entered c.cpu).reg 2) = regionSlice (allocation c.cpu) 0 752 := by
  rw [(entered_frame c.cpu).stack]
  unfold inverseArea allocation regionSlice Crypto.HMACSHA256.stackRegion
  rw [BitVec.add_zero, BitVec.sub_sub]
  rfl

theorem Invocation.local_base {base : Addr} (c : Invocation base) :
    (entered c.cpu).reg 2 = (allocation c.cpu).base + 240#64 := by
  rw [(entered_frame c.cpu).stack]
  unfold allocation Crypto.HMACSHA256.stackRegion
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem Invocation.entered_layout {base : Addr} (c : Invocation base) : CopyLayout (entered c.cpu) := by
  have stackEq : (⟨(entered c.cpu).reg 2, 512⟩ : Crypto.Baseline.Region) =
      regionSlice (allocation c.cpu) 240 512 := by
    unfold regionSlice
    rw [c.local_base]
  obtain ⟨_, kept, _, _⟩ := entered_frame c.cpu
  have a10 : (entered c.cpu).reg 10 = c.cpu.reg 10 := kept _ (by decide)
  have a11 : (entered c.cpu).reg 11 = c.cpu.reg 11 := kept _ (by decide)
  constructor
  · rw [stackEq]
    exact regionSlice_valid _ _ _ c.allocationValid (by change 240 + 512 ≤ 864; decide)
  · rw [a10]; exact c.scalarValid
  · rw [a11]; exact c.coordinateValid
  · rw [stackEq, a10]
    exact fun p h => c.scalarApart p ⟨regionSlice_inside _ _ _ c.allocationValid (by change 240 + 512 ≤ 864; decide) p h.1, h.2⟩
  · rw [stackEq, a11]
    exact fun p h => c.coordinateApart p ⟨regionSlice_inside _ _ _ c.allocationValid (by change 240 + 512 ≤ 864; decide) p h.1, h.2⟩

theorem Invocation.save_grants {base : Addr} (c : Invocation base) : accessGrants prologue c.cpu := by
  change true = true ∧ accessGrants saveCode (allocate.step c.cpu)
  refine ⟨rfl, fixed_grants (regs := [2#5]) (by decide +kernel) ?_⟩
  intro op mem a operandEq
  have finite : saveCode.all (fun i => match operand i with
      | some op => decide (op.base = 2#5 ∧ op.write = true ∧ op.width = .double ∧
          512 ≤ op.offset.toNat ∧ op.offset.toNat + 8 ≤ 616 ∧ op.offset.toNat % 8 = 0)
      | none => false) = true := by decide +kernel
  have detail := List.all_eq_true.mp finite op mem
  rw [operandEq] at detail
  obtain ⟨baseReg, write, double, _, hi, multiple⟩ := of_decide_eq_true detail
  have sp : (allocate.step c.cpu).reg 2#5 = (allocation c.cpu).base + 240#64 := by
    rw [allocate_stack, ← c.local_base]
    exact (BitVec.sub_eq_add_neg (c.cpu.reg 2#5) 624#64).symm.trans (entered_frame c.cpu).stack.symm
  have addr : a.access (allocate.step c.cpu) =
      .write ((allocation c.cpu).base + BitVec.ofNat 64 (240 + a.offset.toNat)) .double := by
    simp only [DataOperand.access, if_pos write, baseReg, double, sp, BitVec.ofNat_add,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]
  have raw := caller_region_write c.cpu.mem (allocation c.cpu) c.allocationValid c.stackWrite 0 864 (by change 0 + 864 ≤ 864; decide)
  have whole : c.cpu.mem.canWrite (allocation c.cpu).base 864 = true := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using raw
  have aligned : (allocation c.cpu).base.toNat % 8 = 0 := by
    unfold allocation Crypto.HMACSHA256.stackRegion
    rw [BitVec.toNat_sub]
    have h := c.stackAligned
    change (2^64 - 864 + (c.cpu.reg 2).toNat) % 2^64 % 8 = 0
    omega
  rw [addr]
  exact InRegion.permitted_write ⟨240 + a.offset.toNat, by change _ + 8 ≤ _; omega, by change _ % 8 = 0; omega, rfl⟩ aligned whole

theorem Invocation.save_replay {base : Addr} (c : Invocation base) :
    NativePath base c.cpu (symbolicTrace prologue c.cpu) (entered c.cpu) := by
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  exact top_fragment (by decide +kernel) pc (c.images.grants .top c.even) c.save_grants

theorem Invocation.inverse_area {base : Addr} (c : Invocation base) : InverseArea (entered c.cpu) := by
  have path := c.save_replay
  have fit : 0 + 752 ≤ (allocation c.cpu).bytes := by change 0 + 752 ≤ 864; decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [(entered_frame c.cpu).stack, BitVec.toNat_sub]
    change 240 ≤ (2^64 - 624 + (c.cpu.reg 2).toNat) % 2^64
    have h := c.available
    have q := (c.cpu.reg 2).isLt
    rw [show 2^64 - 624 + (c.cpu.reg 2).toNat = (c.cpu.reg 2).toNat - 624 + 2^64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [(entered_frame c.cpu).stack, BitVec.toNat_sub]
    have h := c.stackAligned
    change (2^64 - 624 + (c.cpu.reg 2).toNat) % 2^64 % 16 = 0
    omega
  · rw [c.local_region]
    exact regionSlice_valid _ _ _ c.allocationValid fit
  · intro p inside
    rw [c.local_region] at inside
    exact path.readable p 1 (c.stackRead p (regionSlice_inside _ _ _ c.allocationValid fit p inside))
  · intro p inside
    rw [c.local_region] at inside
    have permission := c.stackWrite p (regionSlice_inside _ _ _ c.allocationValid fit p inside)
    have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm path.permissions (fun q => q.w && !q.x) p 1
    simpa only [Arm64.Memory.canWrite, same] using permission

theorem Invocation.inputs_replayed {base : Addr} (c : Invocation base) :
    NativePath base (entered c.cpu) (symbolicTrace inputSetup (entered c.cpu)) (fullInput c.cpu) := by
  let s := entered c.cpu
  have area := c.inverse_area
  have images := c.save_replay.images c.images
  have pc : s.pc = base + 56#64 := (entered_frame c.cpu).pc.trans (congrArg (· + 56#64) c.pc)
  apply top_fragment (ops := inputSetup) (by decide +kernel) pc (images.grants .top c.even)
  apply fixed_grants (regs := [2#5, 10#5, 11#5]) (by decide +kernel)
  intro op seen a shape
  have checked : inputSetup.all (fun op => ((operand op).map (fun arg =>
      decide (arg.width = .double ∧ arg.offset.toNat % 8 = 0 ∧
        (arg.write = true ∧ arg.base = 2#5 ∧ arg.offset.toNat + 8 ≤ 192 ∨
          arg.write = false ∧ (arg.base = 10#5 ∨ arg.base = 11#5) ∧ arg.offset.toNat + 8 ≤ 32)))).getD true) = true := by
    decide +kernel
  have proof := List.all_eq_true.mp checked op seen
  simp only [shape, Option.map_some, Option.getD_some] at proof
  obtain ⟨wide, offset, write | read⟩ := of_decide_eq_true proof
  · obtain ⟨isWrite, fromSP, inside⟩ := write
    have location : a.access s =
        .write ((inverseArea (s.reg 2)).base + BitVec.ofNat 64 (240 + a.offset.toNat)) .double := by
      simp only [DataOperand.access, if_pos isWrite, wide, fromSP, inverseArea, BitVec.ofNat_add,
        ← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rfl
    have aligned : (inverseArea (s.reg 2)).base.toNat % 8 = 0 := by
      unfold inverseArea
      rw [BitVec.toNat_sub]
      have h : (s.reg 2).toNat % 16 = 0 := area.aligned
      change (2^64 - 240 + (s.reg 2).toNat) % 2^64 % 8 = 0
      omega
    have all := area.local_write 0 752 (by decide)
    have whole : s.mem.canWrite (inverseArea (s.reg 2)).base 752 = true := by
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using all
    rw [location]
    exact InRegion.permitted_write ⟨240 + a.offset.toNat, by change _ + 8 ≤ _; omega, by change _ % 8 = 0; omega, rfl⟩ aligned whole
  · obtain ⟨isRead, scalarOrCoordinate, inside⟩ := read
    have access (reg : Reg) (which : a.base = reg) (align : (c.cpu.reg reg).toNat % 8 = 0)
        (readable : c.cpu.mem.canRead (c.cpu.reg reg) 32 = true) (diff : reg ≠ 2) :
        (a.access s).permitted s.mem = true := by
      have unchanged : s.reg reg = c.cpu.reg reg := (entered_frame c.cpu).regs reg diff
      have address : a.access s = .read (c.cpu.reg reg + BitVec.ofNat 64 a.offset.toNat) .double := by
        simp only [DataOperand.access, isRead, if_false, Bool.false_eq_true, wide, which, unchanged, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [address]
      exact InRegion.permitted_read ⟨a.offset.toNat, inside, offset, rfl⟩ align (c.save_replay.readable _ _ readable)
    rcases scalarOrCoordinate with h | h
    · apply access 10 h c.scalarAligned _ (by decide)
      have w := caller_region_read _ _ c.scalarValid c.scalarRead 0 32 (by change 0 + 32 ≤ 32; decide)
      simpa [scalarRegion] using w
    · apply access 11 h c.coordinateAligned _ (by decide)
      have w := caller_region_read _ _ c.coordinateValid c.coordinateRead 0 32 (by change 0 + 32 ≤ 32; decide)
      simpa [coordinateRegion] using w

end Crypto.X25519.Ladder.RISCV64
