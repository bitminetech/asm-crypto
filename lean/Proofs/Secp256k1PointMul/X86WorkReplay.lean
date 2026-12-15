import Proofs.Secp256k1PointMul.X86Call

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)

set_option maxRecDepth 17000
set_option maxHeartbeats 6000000

theorem Work.after_replay {base : Val} {a : Authority} {s t : Cpu} {events}
    (w : Work base a s) (path : LinkedReplay (family base) a s events t)
    (stack : t.regs.get .rsp = s.regs.get .rsp) (live : t.ms = none) : Work base a t := by
  have same : workspace t = workspace s := by simp only [workspace, stack]
  have table p (h : (tableAt base).Contains p) : (byteView t.mem).cells p = (byteView s.mem).cells p := by
    simp [byteView, Arm64.Memory.ofFn, path.keeps_unwritable p (w.readonly p h)]
  have prime := read_limbs_on w.table.valid table 0 (by change 32 ≤ 304; decide)
  have inverse := read_word_on w.table.valid table 32 (by change 40 ≤ 304; decide)
  have coefficient := read_limbs_on w.table.valid table 272 (by change 304 ≤ 304; decide)
  simp only [BitVec.add_zero] at prime
  refine ⟨live, by rw [stack]; exact w.aligned,
    same.symm ▸ w.readable, same.symm ▸ w.writable, w.table, same.symm ▸ w.apart, w.readonly,
    (congrArg (·.value) prime).trans w.primeWord, ?_,
    (congrArg (·.value) coefficient).trans w.coefficientWord,
    (fun i => path.keeps_code ⟨(w.executable i).code, (w.executable i).separate⟩ (w.code i)),
    w.executable, w.addr⟩
  rw [byteView_read64, inverse, ← byteView_read64]
  exact w.inverseWord

theorem Returned.outside_work {base : Val} {a : Authority} {c : Child} {s t : Cpu}
    (w : Work base a s) (r : Returned base c s t) (p : Val) (far : ¬(workspace s).Contains p) :
    t.mem.read p = s.mem.read p := by
  apply r.outside p
  · exact fun hit => far (regionSlice_inside _ c.spillOffset (c.spillBytes + 8) w.readable.valid
      (by cases c <;> change _ ≤ 856 <;> decide) p hit)
  · exact fun hit => far (regionSlice_inside _ 560 8 w.readable.valid (by change _ ≤ 856; decide) p hit)
  · exact fun hit => far (regionSlice_inside _ (568 + c.outOffset) 96 w.readable.valid
      (by cases c <;> change _ ≤ 856 <;> decide) p hit)

theorem Returned.keeps_base {base : Val} {a : Authority} {c : Child} {s t : Cpu}
    (w : Work base a s) (r : Returned base c s t) : copiedBase t = copiedBase s := by
  have second : (secondSlot s).base = s.regs.get .rsp + 192#64 := by
    rw [secondSlot, slot]
    change s.regs.get .rsp - 568#64 + 760#64 = _
    bv_omega
  have result : (resultSlot c s).Disjoint (secondSlot s) :=
    regionSlices_disjoint _ _ _ _ _ w.readable.valid (by cases c <;> decide) (by change 856 ≤ 856; decide)
  have spill : (frameSlot c s).Disjoint (secondSlot s) :=
    regionSlices_disjoint _ _ _ _ _ w.readable.valid (by cases c <;> decide) (by change 856 ≤ 856; decide)
  have link : (linkSlot s).Disjoint (secondSlot s) :=
    regionSlices_disjoint _ 560 8 760 96 w.readable.valid (by decide) (by change 856 ≤ 856; decide)
  unfold copiedBase
  rw [r.stack, ← second]
  apply point_stable (read_slot w 760 96 (by decide)).valid rfl
  intro p here
  exact r.outside p (fun hit => spill p ⟨hit,here⟩) (fun hit => link p ⟨hit,here⟩)
    (fun hit => result p ⟨hit,here⟩)

end Crypto.Secp256k1.PointMul.X86_64
