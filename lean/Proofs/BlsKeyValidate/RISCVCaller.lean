import Proofs.BlsKeyValidate.RISCVLaunch
import Proofs.BlsKeyValidatePoint.RISCVPath

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

namespace Crypto.BlsKeyValidate.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree ScalarBoard ScheduledCode RAMWindow ChunkCodePlacement)
open Crypto.BlsKeyValidatePoint.RISCV64 (parserStatic subgroupStatic ParserStaticImage SubgroupStaticImage NativeRun Path
  CallerMemory callerInput callerOutput code_across_cells native_agree_reg)
open Crypto.BlsKeyValidate.Image (riscvInstructions riscvFetchSuffix)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.Poly1305.RISCV64 (reservedStack savedOffset savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Keccak256 (CodeLoaded byteLength)

def fullStack (s : CPU) : Region := ⟨s.reg 2#5 - 3024#64, 3024⟩
def output (s : CPU) : Region := ⟨s.reg 11#5, 8⟩
def wrapperArea (base : Addr) : Region := ⟨base, byteLength riscvInstructions + 2⟩
def stage (s : CPU) : Region := slice (fullStack s) 2768 144
def saved (s : CPU) : Region := slice (fullStack s) 2912 104
def pointPlacement (s : CPU) : CPU := s.put 2#5 (s.reg 2#5 - 256#64)

def scopeAt (base : Addr) (s : CPU) : BorrowScope where
  shared p := (wrapperArea base).Contains p ∨
    (BlsKeyValidatePoint.RISCV64.wrapperArea (pointBase base)).Contains p ∨
    parserStatic (pointBase base) p ∨ subgroupStatic (pointBase base) s p ∨ (callerInput s).Contains p
  exclusive p := (fullStack s).Contains p ∨ (output s).Contains p

structure Resources (base : Addr) (s : CPU) : Prop where
  room : 3024 ≤ (s.reg 2#5).toNat
  stackAlign : (s.reg 2#5).toNat % 16 = 0
  inputAlign : (callerInput s).base.toNat % 8 = 0
  outputAlign : (output s).base.toNat % 8 = 0
  inputValid : (callerInput s).Valid
  outputValid : (output s).Valid
  stackOutput : (fullStack s).Disjoint (output s)
  readInput : ∀ p, (callerInput s).Contains p → s.mem.canRead p 1 = true
  readStack : ∀ p, (fullStack s).Contains p → s.mem.canRead p 1 = true
  writeStack : ∀ p, (fullStack s).Contains p → s.mem.canWrite p 1 = true
  writeOutput : ∀ p, (output s).Contains p → s.mem.canWrite p 1 = true
  wrapper : CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) base riscvInstructions
  wrapperSuffix : ∀ j (inside : j < riscvFetchSuffix.size),
    UInt8.ofBitVec (s.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + j))) = riscvFetchSuffix[j]
  placement : ChunkCodePlacement riscvInstructions base s.mem
  aligned : base.toNat % 8 = 0
  point : CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) (pointBase base) BlsKeyValidatePoint.Image.riscvInstructions
  pointSuffix : ∀ j (inside : j < BlsKeyValidatePoint.Image.riscvFetchSuffix.size),
    UInt8.ofBitVec (s.mem.read8 (pointBase base + BitVec.ofNat 64
      (byteLength BlsKeyValidatePoint.Image.riscvInstructions + j))) = BlsKeyValidatePoint.Image.riscvFetchSuffix[j]
  pointPlace : ChunkCodePlacement BlsKeyValidatePoint.Image.riscvInstructions (pointBase base) s.mem
  parser : ParserStaticImage (pointBase base) s
  subgroup : SubgroupStaticImage (pointBase base) (pointPlacement s)
  separated : ∀ p, (scopeAt base s).exclusive p → (scopeAt base s).shared p → False
  ram : ∀ p, (scopeAt base s).protected p → RAMWindow p 1
  link : (s.reg 1#5).toNat % 2 = 0

theorem stack_valid {base : Addr} {s : CPU} (r : Resources base s) : (fullStack s).Valid := by
  unfold fullStack Region.Valid
  rw [BlsFpFromBytes.StandardRISCV64.stack_sub _ r.room]
  change (s.reg 2#5).toNat - 3024 + 3024 ≤ 2^64
  have := (s.reg 2#5).isLt
  omega

theorem saved_base (s : CPU) : (saved s).base = savedBase s := by
  unfold saved fullStack slice savedBase
  dsimp only
  bv_omega

theorem saved_valid {base : Addr} {s : CPU} (r : Resources base s) : (saved s).Valid :=
  slice_valid _ 2912 104 (stack_valid r) (by decide : 2912 + 104 ≤ 3024) (by decide)

theorem saved_inside {base : Addr} {s : CPU} (r : Resources base s) {p : Addr} (h : (saved s).Contains p) :
    (fullStack s).Contains p :=
  slice_inside _ 2912 104 (stack_valid r) (by decide : 2912 + 104 ≤ 3024) (by decide) p h

theorem Resources.wrapperAt {base : Addr} {s t : CPU} (r : Resources base s)
    (env : MemorySchedule (scopeAt base s).protected)
    (cells : ∀ p, (wrapperArea base).Contains p → t.mem.cells p = s.mem.cells p) :
    ScheduledCode env riscvInstructions base t := by
  have hit j (hj : j < byteLength riscvInstructions + 2) :
      (wrapperArea base).Contains (base + BitVec.ofNat 64 j) :=
    caller_region_contains_offset (wrapperArea base) r.placement.window.noWrap j hj
  exact code_across_cells r.wrapper r.placement
    (fun j hj => .inl (.inl (hit j hj))) (fun j hj => cells _ (hit j hj))

theorem launched {base : Addr} {s : CPU} {env : MemorySchedule (scopeAt base s).protected} {m : Machine}
    (pc : s.pc = base) (r : Resources base s) (board : ScalarBoard m) (state : StateAgrees m s) :
    ∃ n t, Path (scopeAt base s) env 0 m s (observations launch s) n t ∧
      BorrowAgreement (scopeAt base s).protected (runDecoded launch s) t := by
  have alignment : base.toNat % 2 = 0 := by have := r.aligned; omega
  have grant m (perm : ∀ p, (saved s).Contains p → m.canWrite p 1 = true) :
      ∀ slot ∈ frameSlots, (Access.write (reservedStack s 144 + savedOffset 144 slot) .double).permitted m = true := by
    intro slot member
    have address : reservedStack s 144 + savedOffset 144 slot =
        (saved s).base + BitVec.ofNat 64 (8 * slot.index) := by
      rw [saved_base]
      simp only [reservedStack, savedOffset, savedBase, BitVec.ofNat_add]
      bv_omega
    rw [address]
    have bound := BlsKeyValidatePoint.RISCV64.slot_index_bound slot member
    have al : (saved s).base.toNat % 8 = 0 := by
      rw [saved_base]
      change (s.reg 2#5 - 112#64).toNat % 8 = 0
      rw [BlsFpFromBytes.StandardRISCV64.stack_sub _ (by have := r.room; omega)]
      have := r.stackAlign
      omega
    exact BlsG1Uncompress.RISCV64.write_region _ _ (saved_valid r) perm .double _ (by
      change 8 * slot.index + 8 ≤ 104
      omega) al (by change (8 * slot.index) % 8 = 0; omega)
  have granted := grant s.mem (fun _ hit => r.writeStack _ (saved_inside r hit))
  let v := Crypto.BlsFp6Mul.RISCV64.view (scopeAt base s) s
  have localGrant := grant v.mem (fun p hit => by
    rw [show v.mem = _ from Crypto.BlsFp6Mul.RISCV64.view_mem _ _]
    rw [Crypto.BlsFp6Mul.RISCV64.restricted_write (n := 1) (fun j hj => by
      have zero : j = 0 := by omega
      simpa [zero] using (show (scopeAt base s).exclusive p from .inl (saved_inside r hit)))]
    exact r.writeStack p (saved_inside r hit))
  have trace := launch_public (s := v) (t := s) rfl (Crypto.BlsFp6Mul.RISCV64.view_register _ _ _)
  obtain ⟨n,t,run,observed,stable,same,owned⟩ := retire_ambient_fragment launch_checked (by simpa using pc) alignment
    (r.wrapperAt env (fun _ _ => rfl)) (launch_data _ granted) (launch_data _ localGrant) trace r.ram board state
  exact ⟨n,t,⟨run,observed,stable,owned⟩,same⟩

end Crypto.BlsKeyValidate.RISCV64
