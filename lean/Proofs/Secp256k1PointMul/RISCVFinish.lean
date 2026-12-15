import Proofs.Secp256k1PointMul.RISCVPlatform
import Proofs.Secp256k1PointMul.RISCVRestore
import Proofs.Secp256k1PointMul.RISCVEntryAcc

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.Secp256k1.PointAdd.RISCV64 (source destination copied_limbs copied_outside copy_prefix
  read64_granted write64_granted)
open Crypto.P256.PointLoad (read_word_on)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.Baseline (Region)

set_option maxRecDepth 18000
set_option maxHeartbeats 7500000
attribute [local irreducible] execute

def stored (s : CPU) := execute copyOutput s
def returned (s : CPU) := execute restoreCode (stored s)
def finishEvents (s : CPU) := observations copyOutput s ++ observations restoreCode (stored s)

open Crypto.X25519.Invert.RISCV64 (Op)

private theorem status_kept (ops : List Op) (s : CPU)
    (safe : ops.all (fun op => decide (op.registerTarget ≠ some 10)) = true) :
    (execute ops s).reg 10 = s.reg 10 := by
  induction ops generalizing s with
  | nil => unfold execute; rfl
  | cons op ops ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at safe
    unfold execute at ih ⊢
    exact (ih (op.step s) safe.2).trans (op.keeps_register s 10 safe.1)

private theorem status_step (s : CPU) : (selectRound s).reg 10 = s.reg 10 := by
  have kept (n : Nat) : (selectPrefix (masked s) n).reg 10 = (masked s).reg 10 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (status_kept select (selectPrefix (masked s) n) (by decide +kernel)).trans ih
  exact (status_kept latch (chosen s) (by decide +kernel)).trans ((kept 12).trans
    ((status_kept mask (examined s) (by decide +kernel)).trans (status_kept inspect s (by decide +kernel))))

theorem Rounds.success {base : Addr} {s t : CPU} {n : Nat} {events} (run : Rounds base s t n events)
    (pos : n ≠ 0) : t.reg 10 = 0 := by
  induction run with
  | complete => contradiction
  | @next s m t n first rest cycle tail ih =>
    cases n with
    | succ => exact ih (by omega)
    | zero =>
      cases tail
      obtain ⟨_, a, _, _, _, _, _, ret, _, _, eq, _⟩ := cycle.parts
      rw [eq]
      exact (status_step a).trans ret.success

structure Result (s t : CPU) (p : Point) : Prop where
  value : PointAdd.RISCV64.pointAt t (output s).base = residues p
  stack : t.reg 2#5 = s.reg 2#5
  pc : t.pc = s.reg 1#5
  savedRegs : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  success : t.reg 10 = 0
  outside : ∀ p, ¬(frame s).Contains p → ¬(output s).Contains p → t.mem.cells p = s.mem.cells p

theorem finish {base : Addr} {s savedState mid : CPU} {pre loop} (c : Invocation base s)
    (entry : EntryFrame base s savedState pre)
    (path : Replay (imagesAt base) savedState loop mid) (stayed : LoopFrame savedState mid)
    (w : Work base mid) (point : Point) (raw : accumulator mid = residues point)
    (zero : mid.reg 10 = 0)
    (pc : mid.pc = base + 242#64) (target : mid.reg 9#5 = s.reg 12#5)
    (savedWords : ∀ i : Fin 13, savedState.mem.read64 ((saved s).base + BitVec.ofNat 64 (8 * i.val)) =
      s.reg (frameSlot i.val).register) :
    Replay (imagesAt base) mid (finishEvents mid) (returned mid) ∧ Result s (returned mid) point ∧
      (stored mid).pc = base + 314#64 ∧ (stored mid).reg 2#5 = s.reg 2#5 - 400#64 := by
  let out := stored mid
  have stack := stayed.regs.stack.trans entry.stack
  have workspace := inner_slice stack
  have sp : (source copyOutputLayout mid).base = mid.reg 2#5 := by
    change mid.reg 2#5 + 0#64 = _
    exact BitVec.add_zero _
  have dst : destination copyOutputLayout mid = output s := by
    change (⟨mid.reg 9#5 + 0#64, 96⟩ : Region) = ⟨s.reg 12#5, 96⟩
    rw [target, BitVec.add_zero]
  have src : source copyOutputLayout mid = pointSlot mid 0 := by
    have p : (pointSlot mid 0).base = mid.reg 2#5 := by simpa only [BitVec.add_zero] using pointSlot_base mid 0
    exact congrArg (fun x => (⟨x, 96⟩ : Region)) (sp.trans p.symm)
  have localRead := read_slot w 592 96 (by decide)
  have readable : Crypto.P256.PointLoad.ARM64.Readable mid.mem (source copyOutputLayout mid) := by
    rw [src]
    exact localRead
  have writable := (entry.extend path stayed.regs.stack (fun p far =>
    stayed.outside p (fun hit => far (by
      rw [inner_slice entry.stack] at hit
      exact regionSlice_inside _ 0 880 c.stackRead.valid (by change 880 ≤ 992; decide) p hit)))).keeps_write c.outputWrite
  have dvalid : (destination copyOutputLayout mid).Valid := by rw [dst]; exact writable.valid
  have separate : (destination copyOutputLayout mid).Disjoint (source copyOutputLayout mid) := by
    rw [dst, src]
    intro p hit
    have h := regionSlice_inside _ 592 96 w.readable.valid (by change 688 ≤ 880; decide) p hit.2
    rw [workspace] at h
    apply c.frameOutput p ⟨regionSlice_inside _ 0 880 c.stackRead.valid (by change 880 ≤ 992; decide) p h, hit.1⟩
  have copyRead (i : Nat) (bound : i < 12) :
      (Access.read ((source copyOutputLayout mid).base + BitVec.ofNat 64 (8 * i)) .double).permitted mid.mem = true := by
    apply read64_granted _ _ readable
    · rw [sp]
      have := w.aligned
      omega
    · omega
    · change 8 * i + 8 ≤ 96
      omega
  have copyWrite (i : Nat) (bound : i < 12) :
      (Access.write ((destination copyOutputLayout mid).base + BitVec.ofNat 64 (8 * i)) .double).permitted mid.mem = true := by
    rw [dst]
    exact write64_granted _ _ writable c.targetAligned _ (by omega) (by change 8 * i + 8 ≤ 96; omega)
  have next := fragment_replay (boundary_checked base).2.2.2.2.2.2.2.1 pc w.loaded (w.executable .main)
    (copy_grants copyOutputLayout mid 12 copyRead copyWrite)
  have copied : PointAdd.RISCV64.Copied copyOutputLayout mid out 12 := by
    change PointAdd.RISCV64.Copied copyOutputLayout mid (execute copyOutput mid) 12
    rw [copyOutput, execute_liftPoly]
    exact copy_prefix _ _ _ (by decide) readable.valid dvalid separate
  have outSP : out.reg 2#5 = s.reg 2#5 - 400#64 := (copied.registers _ (by decide)).trans stack
  have outPC : out.pc = base + 314#64 := by
    have p : out.pc = mid.pc + 72#64 := copied.pc
    rw [p, pc, BitVec.add_assoc]
    rfl
  have savedRange : (saved s).Valid := by
    rw [saved_slice]
    exact regionSlice_valid _ 880 104 c.stackRead.valid (by change 984 ≤ 992; decide)
  have savedApart : (regionSlice (frame s) 0 880).Disjoint (saved s) := by
    rw [saved_slice]
    exact regionSlices_disjoint _ _ _ _ _ c.stackRead.valid (by decide) (by change 984 ≤ 992; decide)
  have stays p (there : (saved s).Contains p) : out.mem.cells p = savedState.mem.cells p := by
    have fixed : out.mem.cells p = mid.mem.cells p := copied_outside copied dvalid (by
      rw [dst]
      intro hit
      have frameHit : (frame s).Contains p := by
        rw [saved_slice] at there
        exact regionSlice_inside _ _ _ c.stackRead.valid (by change 984 ≤ 992; decide) p there
      exact c.frameOutput p ⟨frameHit, hit⟩)
    exact fixed.trans (stayed.outside p (by rw [inner_slice entry.stack]; exact fun hit => savedApart p ⟨hit, there⟩))
  have known (i : Fin 13) :
      out.mem.read64 ((saved s).base + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register :=
    (read_word_on savedRange stays _ (by change 8 * i.val + 8 ≤ 104; omega)).trans (savedWords i)
  have savedRead : Crypto.P256.PointLoad.ARM64.Readable out.mem (saved s) := by
    let together := (entry.path.append path).append next
    refine ⟨savedRange, fun p h => ?_⟩
    have inside : (frame s).Contains p := by
      rw [saved_slice] at h
      exact regionSlice_inside _ 880 104 c.stackRead.valid (by change 984 ≤ 992; decide) p h
    have grant : (Access.read p .byte).permitted s.mem = true := by
      simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using c.stackRead.read p inside
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using together.keeps_access (.read p .byte) grant
  have reloading := restore_grants out (fun slot member => by
    have range : ∀ slot ∈ frameSlots, slot.index < 13 := by decide +kernel
    have bounded := range slot member
    have aligned : (saved s).base.toNat % 8 = 0 := by
      change (s.reg 2#5 - 112#64).toNat % 8 = 0
      rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
      change (2^64 - 112 + (s.reg 2#5).toNat) % 8 = 0
      have := c.stackAligned
      omega
    have addr : Crypto.Poly1305.RISCV64.frameSlotAddress 288 out slot =
        (saved s).base + BitVec.ofNat 64 (8 * slot.index) := by
      unfold Crypto.Poly1305.RISCV64.frameSlotAddress Crypto.Poly1305.RISCV64.savedOffset
      rw [outSP, BitVec.ofNat_add]
      change s.reg 2#5 - 400#64 + (288#64 + BitVec.ofNat 64 (8 * slot.index)) =
        s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * slot.index)
      bv_omega
    rw [addr]
    exact read64_granted _ _ savedRead aligned _ (by omega) (by change 8 * slot.index + 8 ≤ 104; omega))
  have close := fragment_replay (boundary_checked base).2.2.2.2.2.2.2.2 outPC (next.keeps_code w.loaded)
    (next.keeps_exec (w.executable .main)) reloading
  have abi : Restored s out (returned mid) := restore_effect s out outSP c.returnAligned known
  refine ⟨next.append close, ⟨?_, abi.stack, abi.returns, abi.saved,
    (status_kept restoreCode out (by decide +kernel)).trans ((copied.registers 10 (by decide)).trans zero), ?_⟩, outPC, outSP⟩
  · have addr : (destination copyOutputLayout out).base = (output s).base := by
      unfold destination
      rw [copied.registers _ (by decide)]
      exact congrArg Region.base dst
    have each (i : Fin 3) := copied_limbs copyOutputLayout mid out copied i
    have main : PointAdd.RISCV64.pointAt out (output s).base = accumulator mid := by
      unfold PointAdd.RISCV64.pointAt accumulator
      have x := each 0
      have y := each 1
      have z := each 2
      rw [addr, sp] at x y z
      simp only [show BitVec.ofNat 64 (32 * (0 : Fin 3).val) = 0#64 from rfl, BitVec.add_zero] at x
      change Crypto.P256.ModAdd.RISCV64.readLimbs out.mem ((output s).base + 32#64) = _ at y
      change Crypto.P256.ModAdd.RISCV64.readLimbs out.mem ((output s).base + 64#64) = _ at z
      rw [x, y, z]
      rfl
    have same : PointAdd.RISCV64.pointAt (returned mid) (output s).base =
        PointAdd.RISCV64.pointAt out (output s).base := by unfold PointAdd.RISCV64.pointAt; rw [abi.memory]
    exact same.trans (main.trans raw)
  · intro p farFrame farOutput
    have unchanged : out.mem.cells p = mid.mem.cells p := copied_outside copied dvalid (by rwa [dst])
    rw [abi.memory, unchanged, stayed.outside p]
    · exact entry.outside p farFrame
    · rw [inner_slice entry.stack]
      exact fun hit => farFrame (regionSlice_inside _ 0 880 c.stackRead.valid (by change 880 ≤ 992; decide) p hit)

end Crypto.Secp256k1.PointMul.RISCV64
