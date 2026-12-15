import Proofs.Secp256k1PointMul.X86Restore

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (Event byteView byteView_read64 byteView_read savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointAdd.X86_64 (source destination Copied copy_prefix copied_limbs)
open Crypto.P256.PointLoad.X86_64 (Readable Writable permits_read permits_write)
open Crypto.P256.PointLoad (read_word_on)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.HMACSHA256.X86_64 (savedOffset)
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell)

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

def stored (s : Cpu) := execute copyOutput s
def returned (s : Cpu) := execute restoreCode (stored s)
def finishEvents (s : Cpu) := parentTrace copyOutput s ++ parentTrace restoreCode (stored s)

structure Result (s t : Cpu) (p : Point) : Prop where
  value : PointAdd.X86_64.pointAt t (output s).base = residues p
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  registers : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : t.ms = none
  success : t.regs.get .rax = 0
  outside : ∀ p, ¬(frame s).Contains p → ¬(output s).Contains p → t.mem.read p = s.mem.read p

theorem finish {base : Val} {a : Authority} {s initial mid : Cpu} {pre loop} (c : Invocation base a s)
    (entry : EntryFrame base a s initial pre) (path : LinkedReplay (family base) a initial loop mid)
    (stayed : LoopFrame initial mid) (w : Work base a mid) (point : Point) (raw : accumulator mid = residues point)
    (pc : mid.rip = base + 378#64) (target : mid.regs.get .rbx = s.regs.get .rdx)
    (savedWords : ∀ i : Fin 6, initial.mem.readSize .q ((saved s).base + BitVec.ofNat 64 (savedOffset i)) =
      s.regs.get (savedReg i)) :
    LinkedReplay (family base) a mid (finishEvents mid) (returned mid) ∧ Result s (returned mid) point ∧
      (stored mid).rip = base + 484#64 ∧ (stored mid).regs.get .rsp = s.regs.get .rsp - 344#64 ∧
      (stored mid).ms = none := by
  let out := stored mid
  have stack := stayed.regs.stack.trans entry.stack
  have innerFrame := inner_slice stack
  have sp : (source copyOutputLayout mid).base = mid.regs.get .rsp := by
    change mid.regs.get .rsp + 0#64 = _
    exact BitVec.add_zero _
  have dst : destination copyOutputLayout mid = output s := by
    change (⟨mid.regs.get .rbx + 0#64, 96⟩ : Region) = ⟨s.regs.get .rdx, 96⟩
    rw [target, BitVec.add_zero]
  have src : source copyOutputLayout mid = firstSlot .double mid := by
    have p : (firstSlot .double mid).base = mid.regs.get .rsp := by
      rw [firstSlot, slot]
      change mid.regs.get .rsp - 568#64 + 568#64 = _
      exact BitVec.sub_add_cancel _ _
    exact congrArg (fun x => (⟨x, 96⟩ : Region)) (sp.trans p.symm)
  have readable : Readable a (source copyOutputLayout mid) := by
    rw [src]
    exact read_slot w 568 96 (by decide)
  have writable : Writable a (destination copyOutputLayout mid) := by rw [dst]; exact c.outputWrite
  have separate : (destination copyOutputLayout mid).Disjoint (source copyOutputLayout mid) := by
    rw [dst, src]
    intro p hit
    have inner := regionSlice_inside _ 568 96 w.readable.valid (by change 664 ≤ 856; decide) p hit.2
    rw [innerFrame] at inner
    exact c.frameOutput p ⟨regionSlice_inside _ 0 856 c.stackRead.valid (by change 856 ≤ 912; decide) p inner, hit.1⟩
  have copied : Copied copyOutputLayout mid out 12 := copy_prefix _ _ _ (by decide) w.live readable.valid writable.valid separate
  have next := fragment_replay boundary_checked.2.2.2.2.2.2.2.1 pc (w.code .main) (w.executable .main)
    (copy_grants copyOutputLayout mid 12 w.live
      (fun i h => permits_read readable _ _ (by change 8 * i + 8 ≤ 96; omega))
      (fun i h => permits_write writable _ _ (by change 8 * i + 8 ≤ 96; omega))) copied.live
  have outSP : out.regs.get .rsp = s.regs.get .rsp - 344#64 := (copied.registers _ (by decide)).trans stack
  have outPC : out.rip = base + 484#64 := by
    have result : out.rip = mid.rip + 106#64 := copied.pc
    rw [result, pc, BitVec.add_assoc]
    rfl
  have copyOutside p (far : ¬(output s).Contains p) : out.mem.read p = mid.mem.read p := by
    have outside : ¬(destination copyOutputLayout mid).Contains p := by rwa [dst]
    have distance := caller_outside_delta _ writable.valid p outside
    have stable : (byteView out.mem).cells p = (byteView mid.mem).cells p := by
      rw [copied.memory]
      exact writeWords_outside _ _ _ 12 p distance
    rw [← byteView_read, ← byteView_read]
    exact read8_of_cell _ stable
  have savedRange : (saved s).Valid := by
    rw [saved_slice]
    exact regionSlice_valid _ 864 48 c.stackRead.valid (by change 912 ≤ 912; decide)
  have savedApart : (regionSlice (frame s) 0 856).Disjoint (saved s) := by
    rw [saved_slice]
    exact regionSlices_disjoint _ _ _ _ _ c.stackRead.valid (by decide) (by change 912 ≤ 912; decide)
  have known (i : Fin 6) :
      out.mem.readSize .q ((saved s).base + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i) := by
    have remains p (inside : (saved s).Contains p) : (byteView out.mem).cells p = (byteView initial.mem).cells p := by
      have inFrame : (frame s).Contains p := by
        rw [saved_slice] at inside
        exact regionSlice_inside _ 864 48 c.stackRead.valid (by change 912 ≤ 912; decide) p inside
      have fixed := copyOutside p (fun hit => c.frameOutput p ⟨inFrame, hit⟩)
      have kept := stayed.outside p (by rw [inner_slice entry.stack]; exact fun hit => savedApart p ⟨hit, inside⟩)
      simp only [byteView, Arm64.Memory.ofFn]
      exact congrArg (fun x => some (none, x)) (fixed.trans kept)
    have word := read_word_on savedRange remains (savedOffset i) (by change 8 * (5 - i.val) + 8 ≤ 48; omega)
    rw [byteView_read64, word, ← byteView_read64]
    exact savedWords i
  have link : out.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    have held p (hit : (returnSlot s).Contains p) : (byteView out.mem).cells p = (byteView s.mem).cells p := by
      have outside : ¬(frame s).Contains p := fun inside => c.frameReturn p ⟨inside, hit⟩
      have far : ¬(workspace initial).Contains p := by
        rw [inner_slice entry.stack]
        exact fun inside => outside (regionSlice_inside _ 0 856 c.stackRead.valid (by change 856 ≤ 912; decide) p inside)
      have same := (copyOutside p (fun inside => c.outputReturn p ⟨inside, hit⟩)).trans
        ((stayed.outside p far).trans (entry.outside p outside))
      simp only [byteView, Arm64.Memory.ofFn]
      exact congrArg (fun x => some (none, x)) same
    have word := read_word_on c.returnRead.valid held 0 (by change 8 ≤ 8; decide)
    simp only [BitVec.add_zero] at word
    exact (byteView_read64 _ _).trans (word.trans (byteView_read64 _ _).symm)
  have abi : Restored s out (returned mid) := restore_effect c outSP copied.live link known
  have close := fragment_replay boundary_checked.2.2.2.2.2.2.2.2 outPC
    (next.keeps_code ⟨(w.executable .main).code, (w.executable .main).separate⟩ (w.code .main))
    (w.executable .main) (restore_grants c copied.live outSP) abi.live
  refine ⟨next.append close, ⟨?_, abi.stack, abi.pc, abi.registers, abi.live, abi.success, ?_⟩, outPC, outSP, copied.live⟩
  · have addr : (destination copyOutputLayout out).base = (output s).base := by
      unfold destination
      rw [copied.registers _ (by decide)]
      exact congrArg Region.base dst
    have each (i : Fin 3) := copied_limbs copyOutputLayout mid out copied i
    have main : PointAdd.X86_64.pointAt out (output s).base = accumulator mid := by
      unfold PointAdd.X86_64.pointAt accumulator
      have x := each 0
      have y := each 1
      have z := each 2
      rw [addr, sp] at x y z
      simp only [show BitVec.ofNat 64 (32 * (0 : Fin 3).val) = 0#64 from rfl, BitVec.add_zero] at x
      change Crypto.P256.ModAdd.ARM64.readLimbs (byteView out.mem) ((output s).base + 32#64) = _ at y
      change Crypto.P256.ModAdd.ARM64.readLimbs (byteView out.mem) ((output s).base + 64#64) = _ at z
      rw [x, y, z]
      rfl
    have same : PointAdd.X86_64.pointAt (returned mid) (output s).base =
        PointAdd.X86_64.pointAt out (output s).base := by unfold PointAdd.X86_64.pointAt; rw [abi.memory]
    exact same.trans (main.trans raw)
  · intro p farFrame farOutput
    rw [abi.memory, copyOutside p farOutput, stayed.outside p]
    · exact entry.outside p farFrame
    · rw [inner_slice entry.stack]
      exact fun hit => farFrame (regionSlice_inside _ 0 856 c.stackRead.valid (by change 856 ≤ 912; decide) p hit)

end Crypto.Secp256k1.PointMul.X86_64
