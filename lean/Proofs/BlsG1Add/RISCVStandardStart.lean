import Proofs.BlsG1Add.RISCVCapture
import Proofs.BlsG1Add.RISCVStandardPlanRun

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 4500000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.RISCV64 (capture capture_effect)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Poly1305.RISCV64 (Op execute scalar)
open Crypto.AES128CTR.RISCV64 (run_core DataGrants FixedOperands DataOperand observations)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFp2Mul (read_field_agree)

def aesOps (ops : List Op) : List Crypto.AES128CTR.RISCV64.Op := ops.map .core

theorem fragment_path {initial s : CPU} {off : Nat} {ops : List Op}
    (placed : Placed initial s) (pc : s.pc = initial.pc + BitVec.ofNat 64 off)
    (checked : checkFragment StandardImage.riscvInstructions off (aesOps ops) = true)
    (grants : DataGrants (aesOps ops) s) :
    Path initial s (observations (aesOps ops) s) (execute ops s) := by
  have path := Path.one placed Image.wrapper checked pc grants
  rw [show Crypto.AES128CTR.RISCV64.runDecoded (aesOps ops) s = execute ops s from run_core _ _] at path
  exact path

def savedArea (s : CPU) : Region := slice (stackRegion s) 1392 112

theorem saved_base (s : CPU) : (savedArea s).base = s.reg 2-112#64 := by
  change s.reg 2-1504#64+1392#64 = s.reg 2-112#64
  bv_omega

theorem saved_valid {base : Addr} (c : Invocation base) : (savedArea c.cpu).Valid :=
  slice_valid _ 1392 112 c.stackValid (by change 1504 ≤ 1504; decide) (by decide)

theorem saved_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (savedArea c.cpu).Contains p → (stackRegion c.cpu).Contains p :=
  slice_inside _ 1392 112 c.stackValid (by change 1504 ≤ 1504; decide) (by decide) p

theorem saved_away_work {base : Addr} (c : Invocation base) :
    (savedArea c.cpu).Disjoint (workRegion (layout c.cpu)) := by
  rw [work_slice]
  intro p both
  exact (Crypto.BlsFp12Conjugate.slices_disjoint _ 672 720 1392 112 c.stackValid
    (by decide) (by change 1504 ≤ 1504; decide) (by decide) (by decide)) p ⟨both.2,both.1⟩

theorem saved_away_spill {base : Addr} (c : Invocation base) :
    (savedArea c.cpu).Disjoint (layout c.cpu).spill := by
  rw [spill_slice]
  intro p both
  exact (Crypto.BlsFp12Conjugate.slices_disjoint _ 592 80 1392 112 c.stackValid
    (by decide) (by change 1504 ≤ 1504; decide) (by decide) (by decide)) p ⟨both.2,both.1⟩

def savedMemory (s : CPU) : Arm64.Memory :=
  writeWords s.mem (savedArea s).base (fun i => s.reg (frameSlot i).register) 13

def captured (s : CPU) := execute capture s

theorem capture_memory (s : CPU) : (captured s).mem = savedMemory s := by
  unfold savedMemory
  rw [saved_base]
  exact (capture_effect s).memory

theorem capture_outside {base : Addr} (c : Invocation base) (p : Addr) (away : ¬(savedArea c.cpu).Contains p) :
    (captured c.cpu).mem.cells p = c.cpu.mem.cells p := by
  rw [capture_memory,savedMemory]
  exact writeWords_outside _ _ _ 13 p (by
    have h := caller_outside_delta _ (saved_valid c) _ away
    change 112 ≤ _ at h
    omega)

private def captureRest : List Op := capture.drop 1

private theorem capture_data {base : Addr} (c : Invocation base) : DataGrants (aesOps capture) c.cpu := by
  let head : Crypto.AES128CTR.RISCV64.Op := .core (scalar (.addi 2 2 (-832#64)) 4)
  let start := (c.cpu.advance 4).put 2 (c.cpu.reg 2+(-832#64))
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
      (List.range 13).map (fun i => ⟨true, 2#5, BitVec.ofNat 64 (720 + 8 * i), Crypto.RISCV64.Width.double⟩) := by decide +kernel
  have inList := List.mem_filterMap.mpr ⟨op, member, found⟩
  rw [forms] at inList
  obtain ⟨i, fits, rfl⟩ := List.mem_map.mp inList
  have hi := List.mem_range.mp fits
  have sp : start.reg 2#5 = (layout c.cpu).work := by
    change ((c.cpu.advance 4).put 2#5 (c.cpu.reg 2+(-832#64))).reg 2#5 = _
    rw [Crypto.RISCV64.reg_put,if_neg (by decide : (2#5 : Reg) ≠ 0),if_pos rfl]
    rw [← BitVec.sub_eq_add_neg]
    rfl
  change (Access.write (start.reg 2#5+BitVec.ofNat 64 (720 + 8 * i)) .double).permitted c.cpu.mem = true
  rw [sp,show (layout c.cpu).work = (stackRegion c.cpu).base+672#64 from by
    exact congrArg Region.base (work_slice c.cpu), BitVec.add_assoc,← show BitVec.ofNat 64 672 = 672#64 from rfl,
    ← BitVec.ofNat_add]
  exact c.writeStack (672+(720 + 8 * i)) (by omega) (by change 672 + (720 + 8 * i) + 8 ≤ 1504; omega)

theorem capture_path {base : Addr} (c : Invocation base) :
    Path c.cpu c.cpu (observations (aesOps capture) c.cpu) (captured c.cpu) ∧
      AtWrapper c.cpu (captured c.cpu) 62 ∧
      View (layout c.cpu) (captured c.cpu).mem (inputValue (layout c.cpu) c.cpu.mem false)
        (inputValue (layout c.cpu) c.cpu.mem true) (fun _ => none) := by
  have head := fragment_path c.placed (show c.cpu.pc = c.cpu.pc+BitVec.ofNat 64 0 by simp)
    (by decide +kernel : checkFragment StandardImage.riscvInstructions 0 (aesOps capture) = true) (capture_data c)
  have info := capture_effect c.cpu
  have initial : Pools c.cpu c.cpu := ⟨by intro op; unfold readLimbs; exact c.modulusMatches op,c.inverseMatches⟩
  have input (side : Bool) (i : Fin 3) :
      inputValue (layout c.cpu) (captured c.cpu).mem side i = inputValue (layout c.cpu) c.cpu.mem side i := by
    apply congrArg Crypto.BlsFpNeg.Words.value
    apply read_field_agree _ (inputSlot_valid (layout_valid c) side i)
    intro p inside
    exact capture_outside c p (fun h => c.stackSource side p ⟨saved_inside c p h,
      inputSlot_inside (layout_valid c) side i p inside⟩)
  exact ⟨head,⟨info.pc,info.first,info.second,info.dst,info.stack,head.keeps_placed c.placed,
    (fun op => (entry_windows c op).transport (fun a h => head.keeps_grant a h)), (head.frame c.permissions).1,
    pools_kept c head c.permissions initial⟩,⟨input false,input true,by intro i n h; cases h⟩⟩

end Crypto.BlsG1Add.Standard.RISCV64
