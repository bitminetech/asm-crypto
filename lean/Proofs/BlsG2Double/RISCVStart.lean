import Proofs.BlsG2Double.RISCVCapture
import Proofs.BlsG2Double.RISCVContext
import Proofs.BlsG2Double.RISCVLoopPath

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 4500000

namespace Crypto.BlsG2Double.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64 (DataGrants FixedOperands DataOperand observations run_core)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFp6Neg (fp2_bytes_agree)

def savedArea (s : CPU) : Region := slice (stackRegion s) 864 32

theorem saved_base (s : CPU) : (savedArea s).base = s.reg 2-32#64 := by
  change s.reg 2-896#64+864#64 = s.reg 2-32#64
  bv_omega

theorem saved_valid {base : Addr} (c : Invocation base) : (savedArea c.cpu).Valid :=
  slice_valid _ 864 32 c.stackValid (by change 896 ≤ 896; decide) (by decide)

theorem saved_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (savedArea c.cpu).Contains p → (stackRegion c.cpu).Contains p :=
  slice_inside _ 864 32 c.stackValid (by change 896 ≤ 896; decide) (by decide) p

theorem saved_away_work {base : Addr} (c : Invocation base) :
    (savedArea c.cpu).Disjoint (workRegion (layout c.cpu)) := by
  rw [work_slice]
  intro p both
  exact (Crypto.BlsFp12Conjugate.slices_disjoint _ 384 480 864 32 c.stackValid
    (by decide) (by change 896 ≤ 896; decide) (by decide) (by decide)) p ⟨both.2,both.1⟩

theorem saved_away_spill {base : Addr} (c : Invocation base) :
    (savedArea c.cpu).Disjoint (layout c.cpu).spill := by
  rw [spill_slice]
  intro p both
  exact (Crypto.BlsFp12Conjugate.slices_disjoint _ 0 384 864 32 c.stackValid
    (by decide) (by change 896 ≤ 896; decide) (by decide) (by decide)) p ⟨both.2,both.1⟩

def savedMemory (s : CPU) : Arm64.Memory :=
  writeWords s.mem (savedArea s).base (fun i => s.reg (compactSaved i)) 3

def captured (s : CPU) := execute capture s

theorem capture_memory (s : CPU) : (captured s).mem = savedMemory s := by
  unfold savedMemory
  rw [saved_base]
  exact (capture_effect s).memory

theorem capture_outside {base : Addr} (c : Invocation base) (p : Addr) (away : ¬(savedArea c.cpu).Contains p) :
    (captured c.cpu).mem.cells p = c.cpu.mem.cells p := by
  rw [capture_memory,savedMemory]
  exact writeWords_outside _ _ _ 3 p (by
    have h := caller_outside_delta _ (saved_valid c) _ away
    change 32 ≤ _ at h
    omega)

private def captureRest : List Op := capture.drop 1

private theorem capture_data {base : Addr} (c : Invocation base) : DataGrants (aesOps capture) c.cpu := by
  let head : Crypto.AES128CTR.RISCV64.Op := .core (scalar (.addi 2 2 (-512#64)) 2)
  let start := (c.cpu.advance 2).put 2 (c.cpu.reg 2+(-512#64))
  have run : head.step c.cpu = start := rfl
  have split : aesOps capture = head :: aesOps captureRest := rfl
  rw [split]
  change ((head.accesses c.cpu).drop 1).all (Access.permitted c.cpu.mem) = true ∧
    DataGrants (aesOps captureRest) (head.step c.cpu)
  rw [run]
  refine ⟨rfl,?_⟩
  have fixed : FixedOperands [2#5] (aesOps captureRest) := .of_check (by decide +kernel)
  apply DataGrants.of_fixed_operands _ _ _ fixed
  intro op member a found
  have forms : (aesOps captureRest).filterMap Crypto.AES128CTR.RISCV64.Op.memoryOperand =
      (List.range 3).map (fun i => ⟨true, 2#5, BitVec.ofNat 64 (480 + 8 * i), Crypto.RISCV64.Width.double⟩) := by decide +kernel
  have inList := List.mem_filterMap.mpr ⟨op, member, found⟩
  rw [forms] at inList
  obtain ⟨i, fits, rfl⟩ := List.mem_map.mp inList
  have hi := List.mem_range.mp fits
  have sp : start.reg 2#5 = (layout c.cpu).work := by
    change ((c.cpu.advance 2).put 2#5 (c.cpu.reg 2+(-512#64))).reg 2#5 = _
    rw [Crypto.RISCV64.reg_put,if_neg (by decide : (2#5 : Reg) ≠ 0),if_pos rfl]
    rw [← BitVec.sub_eq_add_neg]
    rfl
  change (Access.write (start.reg 2#5+BitVec.ofNat 64 (480 + 8 * i)) .double).permitted c.cpu.mem = true
  rw [sp,show (layout c.cpu).work = (stackRegion c.cpu).base+384#64 from by
    exact congrArg Region.base (work_slice c.cpu), BitVec.add_assoc,← show BitVec.ofNat 64 384 = 384#64 from rfl,
    ← BitVec.ofNat_add]
  exact c.writeStack (384+(480 + 8 * i)) (by omega) (by change 384 + (480 + 8 * i) + 8 ≤ 896; omega)

theorem capture_path {base : Addr} (c : Invocation base) :
    Path c.cpu c.cpu (observations (aesOps capture) c.cpu) (captured c.cpu) ∧
      AtWrapper c.cpu (captured c.cpu) 12 ∧
      View (layout c.cpu) (captured c.cpu).mem (inputValue (layout c.cpu) c.cpu.mem) (fun _ => none) := by
  have head := fragment_path c.placed (show c.cpu.pc = c.cpu.pc+BitVec.ofNat 64 0 by simp)
    wrapper_sites.1 (capture_data c)
  have info := capture_effect c.cpu
  have initial : Pool c.cpu c.cpu := ⟨c.modulusMatches,c.arithmeticModulus,c.inverseMatches⟩
  refine ⟨head,⟨info.pc,info.src,info.dst,info.stack,head.keeps_placed c.placed,
    (entry_windows c).transport (fun a h => head.keeps_grant a h), (head.frame c.permissions).1,
    pool_kept c head c.permissions initial, (fun a h => head.keeps_grant a h), ?_⟩,⟨?_, by intro i n h; cases h⟩⟩
  · intro i stable
    change (execute capture c.cpu).reg (savedReg i) = _
    rw [← run_core capture c.cpu]
    apply Crypto.AES128CTR.RISCV64.run_keeps_register
    intro op member
    have checked : ∀ j : Fin 13, unspilled j → (aesOps capture).all
        (fun instruction => decide (instruction.registerTarget ≠ some (savedReg j))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp (checked i stable) op member)
  · intro i
    apply congrArg Crypto.BlsFp2Add.Coefficients.values
    apply fp2_bytes_agree _ _ (inputSlot_valid (layout_valid c) i)
    intro p inside
    exact capture_outside c p (fun h => c.stackSource p ⟨saved_inside c p h,
    inputSlot_inside (layout_valid c) i p inside⟩)

end Crypto.BlsG2Double.RISCV64
