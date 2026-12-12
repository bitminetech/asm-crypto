import Proofs.BlsFp6AddStandard.RISCVEntry
import Proofs.BlsFp2AddStandard.RISCVResult

namespace Crypto.BlsFp6AddStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

local notation "Fp2" => Crypto.BlsFp2AddStandard.RISCV64.Resources
local notation "childStack" => Crypto.BlsFp2AddStandard.RISCV64.stack
local notation "childLeft" => Crypto.BlsFp2AddStandard.RISCV64.left
local notation "childRight" => Crypto.BlsFp2AddStandard.RISCV64.right
local notation "childDst" => Crypto.BlsFp2AddStandard.RISCV64.destination
local notation "childPool" => Crypto.BlsFp2AddStandard.RISCV64.constants

theorem Path.permissions {s t u : CPU} {events : List (List Access)} (path : Path s t events u) :
    ∀ p, u.mem.perm p = t.mem.perm p := by
  have perm {code : List (Array UInt8)} {addr : Addr} {x y : CPU} {trace : List (List Access)}
      (replay : Replay code addr x trace y) : ∀ p, y.mem.perm p = x.mem.perm p := by
    induction replay with
    | nil => intro p; rfl
    | @step x _ op _ _ _ _ ih => intro p; exact (ih p).trans (op.permissions x p)
  induction path with
  | nil => intro p; rfl
  | segment _ replay _ ih => intro p; exact (ih p).trans (perm replay p)

theorem read_words_same (s t : CPU) (r : Region) (size : r.bytes = 48) (valid : r.Valid)
    (held : ∀ p, r.Contains p → t.mem.cells p = s.mem.cells p) :
    readLimbs t.mem r.base = readLimbs s.mem r.base := by
  change readWords t.mem r.base = readWords s.mem r.base
  apply Crypto.BlsFp2Add.ARM64.words_from_read
  intro i
  have equal : t.mem.read64 (r.base + BitVec.ofNat 64 (8 * i.val)) =
      s.mem.read64 (r.base + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    apply held
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by rw [size]; have := i.isLt; have := j.isLt; omega)
  rw [equal]
  fin_cases i <;> simp [readWords, nthWord]

structure Ready (s : CPU) (i : Fin 3) (t : CPU) : Prop where
  pc : t.pc = childBase s.pc
  link : t.reg 1#5 = resume s.pc i
  sp : t.reg 2#5 = (upper s).base
  a : childLeft t = lane (left s) i
  b : childRight t = lane (right s) i
  out : childDst t = lane (destination s) i

theorem stack_shape {s t : CPU} {i} (ready : Ready s i t) : childStack t = lower s := by
  unfold Crypto.BlsFp2AddStandard.RISCV64.stack Crypto.BlsFp2AddStandard.RISCV64.frameBase lower regionSlice stack
  rw [ready.sp, upper_base]
  simp [BitVec.sub_sub]

theorem pool_shape {s t : CPU} {i} (ready : Ready s i t) : childPool t = constants s := by
  simp [Crypto.BlsFp2AddStandard.RISCV64.constants, constants, ready.pc]

structure Inputs (s t : CPU) : Prop where
  left : ∀ p, (left s).Contains p → t.mem.cells p = s.mem.cells p
  right : ∀ p, (right s).Contains p → t.mem.cells p = s.mem.cells p
  pool : ∀ p, (constants s).Contains p → t.mem.cells p = s.mem.cells p

def child_resources {base : Addr} (c : Resources base) {i t events}
    (path : Path c.cpu c.cpu events t) (r : Ready c.cpu i t) (data : Inputs c.cpu t) :
    Fp2 (childBase c.cpu.pc) := by
  have a p (hit : (childLeft t).Contains p) := lane_inside rfl c.leftReadable.extent i (r.a ▸ hit)
  have b p (hit : (childRight t).Contains p) := lane_inside rfl c.rightReadable.extent i (r.b ▸ hit)
  have out p (hit : (childDst t).Contains p) := lane_inside rfl c.outExtent i (r.out ▸ hit)
  have work p (hit : (childStack t).Contains p) :=
    regionSlice_inside _ 0 32 c.stackReadable.extent (by change 32 ≤ 64; decide) p (show (regionSlice (stack c.cpu) 0 32).Contains p from (stack_shape r ▸ hit : (lower c.cpu).Contains p))
  have code (im : Crypto.BlsFp2AddStandard.RISCV64.ImageId) :
      Crypto.BlsFp2AddStandard.RISCV64.codeRegion t im = codeRegion c.cpu (.child im) := by
    unfold Crypto.BlsFp2AddStandard.RISCV64.codeRegion codeRegion
    rw [child_address r.pc im]
    rfl
  have stackNumber : (t.reg 2#5).toNat = (c.cpu.reg 2#5).toNat - 32 := by
    rw [r.sp, upper_base, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 32 ≤ _; have := c.stackNoWrap; omega))]
    rfl
  have permissions := path.permissions
  have reads (p : Addr) (before : c.cpu.mem.canRead p 1 = true) : t.mem.canRead p 1 = true := by
    have kept := path.keeps_permission (.read p .byte)
      (by simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using before)
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using kept
  have writes : ∀ p, t.mem.canWrite p 1 = c.cpu.mem.canWrite p 1 := fun p =>
    allPerm_eq_of_perm permissions (fun x => x.w && !x.x) p 1
  refine {
    cpu := t, pc := r.pc, placed := (path.keeps_placed c.placed).for_child r.pc
    codeExtent := fun im => (code im).symm ▸ c.codeExtent (.child im)
    alignedSP := by rw [stackNumber]; have := c.alignedSP; have := c.stackNoWrap; omega
    stackNoWrap := by rw [stackNumber]; have := c.stackNoWrap; omega
    linkAligned := ?_
    alignedLeft := r.a.symm ▸ lane_aligned c.alignedLeft i
    alignedRight := r.b.symm ▸ lane_aligned c.alignedRight i
    alignedOut := r.out.symm ▸ lane_aligned c.alignedOut i
    alignedTable := (pool_shape r).symm ▸ c.alignedTable
    leftReadable := ⟨r.a.symm ▸ lane_valid rfl c.leftReadable.extent i,
      fun p hit => reads p (c.leftReadable.read p (a p hit))⟩
    rightReadable := ⟨r.b.symm ▸ lane_valid rfl c.rightReadable.extent i,
      fun p hit => reads p (c.rightReadable.read p (b p hit))⟩
    tableReadable := ⟨(pool_shape r).symm ▸ c.tableReadable.extent,
      fun p hit => reads p (c.tableReadable.read p (pool_shape r ▸ hit))⟩
    stackReadable := ⟨(stack_shape r).symm ▸ regionSlice_valid _ 0 32 c.stackReadable.extent
      (by change 32 ≤ 64; decide), fun p hit => reads p (c.stackReadable.read p (work p hit))⟩
    outExtent := r.out.symm ▸ lane_valid rfl c.outExtent i
    writeStack := fun p hit => (writes p).trans (c.writeStack p (work p hit))
    writeOut := fun p hit => (writes p).trans (c.writeOut p (out p hit))
    outSepLeft := fun p ⟨o,l⟩ => c.outSepLeft p ⟨out p o,a p l⟩
    outSepRight := fun p ⟨o,bh⟩ => c.outSepRight p ⟨out p o,b p bh⟩
    outSepCode := fun im p ⟨o,h⟩ => c.outSepCode (.child im) p ⟨out p o,code im ▸ h⟩
    outSepTable := fun p ⟨o,h⟩ => c.outSepTable p ⟨out p o,pool_shape r ▸ h⟩
    stackSepLeft := fun p ⟨w,l⟩ => c.stackSepLeft p ⟨work p w,a p l⟩
    stackSepRight := fun p ⟨w,bh⟩ => c.stackSepRight p ⟨work p w,b p bh⟩
    stackSepCode := fun im p ⟨w,h⟩ => c.stackSepCode (.child im) p ⟨work p w,code im ▸ h⟩
    stackSepTable := fun p ⟨w,h⟩ => c.stackSepTable p ⟨work p w,pool_shape r ▸ h⟩
    stackSepOut := fun p ⟨w,o⟩ => c.stackSepOut p ⟨work p w,out p o⟩
    poolMatches := ?_
    leftCanonical := ?_
    rightCanonical := ?_ }
  · rw [r.link, resume]
    have even := c.placed.even .caller
    change c.cpu.pc.toNat % 2 = 0 at even
    fin_cases i <;> simp [callOffset, BitVec.toNat_add, Nat.mod_mod_of_dvd, Nat.add_mod, even]
  · rw [pool_shape r, read_words_same c.cpu t (constants c.cpu) rfl c.tableReadable.extent data.pool]
    exact c.poolMatches
  · intro hi
    rw [r.a]
    have valid := Crypto.BlsFp2AddStandard.RISCV64.lane_valid rfl (lane_valid rfl c.leftReadable.extent i) hi
    rw [read_words_same c.cpu t _ rfl valid (fun _ hit =>
      data.left _ (lane_inside rfl c.leftReadable.extent i
        (Crypto.BlsFp2AddStandard.RISCV64.lane_inside rfl (lane_valid rfl c.leftReadable.extent i) hi hit)))]
    exact c.leftCanonical i hi
  · intro hi
    rw [r.b]
    have valid := Crypto.BlsFp2AddStandard.RISCV64.lane_valid rfl (lane_valid rfl c.rightReadable.extent i) hi
    rw [read_words_same c.cpu t _ rfl valid (fun _ hit =>
      data.right _ (lane_inside rfl c.rightReadable.extent i
        (Crypto.BlsFp2AddStandard.RISCV64.lane_inside rfl (lane_valid rfl c.rightReadable.extent i) hi hit)))]
    exact c.rightCanonical i hi

end Crypto.BlsFp6AddStandard.RISCV64
