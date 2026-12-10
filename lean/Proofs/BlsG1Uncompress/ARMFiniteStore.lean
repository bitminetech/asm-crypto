import Proofs.BlsG1Uncompress.ARMStoreOne
import Proofs.BlsG1Uncompress.ARMExit

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_read caller_region_write runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFpNeg (FieldElement ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.ARM64 (frameMem)
open EthLib.Base.ByteOrder (toLE toLE_ofLE)
open Crypto.BlsG2Add.ARM64 (CopyReady)

def localPoint (s : State) : Region := regionSlice (frame s) 1136 144

theorem local_point_base (s : State) : (localPoint s).base = workingStack s := by
  change (xArea s).base = _
  exact x_base s

private theorem copy_ready {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s 0x1c0) (ctx : Context base c.cpu s) :
    CopyReady s s.sp (s.readReg64 .x20) 9 := by
  have source : copiedRegion s.sp (2 * 9) = localPoint c.cpu := by
    change (⟨s.sp, 144⟩ : Region) = ⟨(localPoint c.cpu).base, 144⟩
    rw [cur.stack, local_point_base]
  have target : copiedRegion (s.readReg64 .x20) (2 * 9) = output c.cpu := by
    change (⟨s.readReg64 .x20, 144⟩ : Region) = _
    rw [cur.outputPointer]
    rfl
  have valid := local_valid c 1136 144 (by decide)
  refine ⟨source.symm ▸ valid, target.symm ▸ c.outputValid, ?_, ?_, ?_⟩
  · rw [source, target]
    exact fun p ⟨dst, src⟩ => c.stackOutput p ⟨local_inside c 1136 144 (by decide) src, dst⟩
  · intro i
    rw [cur.stack, ← local_point_base]
    exact caller_region_read _ _ valid
      (fun p h => ctx.read p (c.readFrame p (local_inside c 1136 144 (by decide) h))) _ _
      (by change 8 * i.val + 8 ≤ 144; have bound := i.isLt; omega)
  · intro i
    rw [cur.outputPointer]
    exact caller_region_write _ _ c.outputValid (fun p h => ctx.write p (c.writeOutput p h)) _ _
      (by change 8 * i.val + 8 ≤ 144; have bound := i.isLt; omega)

private theorem point_copy_checked : Checked 0x1c0 (slice 0x1c0 0x210) := by decide +kernel

private def keepPointers (i : Nat) : Bool := i == 19 || i == 20 || i == 21

structure PointStored (base : Address) (origin before out : State) : Prop where
  cursor : Cursor base origin out ExitLane.success.offset
  x : readWords out.mem (output origin).base = readWords before.mem (xArea origin).base
  y : readWords out.mem ((output origin).base + 48#64) = readWords before.mem (yArea origin).base
  z : readWords out.mem ((output origin).base + 96#64) = readWords before.mem (zArea origin).base
  outside : ∀ p, ¬(output origin).Contains p → out.mem.cells p = before.mem.cells p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3700000 in
theorem emit_point_traced {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s 0x1c0) (ctx : Context base c.cpu s) :
    ∃ out, LinkedExecution (imageAt base) s (pointCopyEvents s.pc s.sp (s.readReg64 .x20)) out ∧
      PointStored base c.cpu s out := by
  have done := copy_point s (copy_ready c cur ctx)
  obtain ⟨_, replay, run⟩ := wrapper_segment point_copy_checked cur.pc (ctx.loaded .wrapper) (done.live.trans cur.live)
  have seen := (Crypto.BlsG2Neg.ARM64.replay_observes replay).trans (point_observations s (copy_ready c cur ctx))
  rw [seen] at run
  have saved := decoded_register_frame keepPointers (slice 0x1c0 0x210) s (by decide +kernel)
  refine ⟨_, run, ⟨⟨?_, done.stack.trans cur.stack, (saved.regs 19 (by decide)).trans cur.inputPointer,
    (saved.regs 20 (by decide)).trans cur.outputPointer, (saved.regs 21 (by decide)).trans cur.header,
    done.live.trans cur.live⟩, ?_, ?_, ?_, ?_⟩⟩
  · rw [done.pc, cur.pc, BitVec.add_assoc]
    rfl
  · have copy := copied_words48 s.mem (s.readReg64 .x20) s.sp 18 0 (by decide) (by decide)
    simp only [Nat.mul_zero, BitVec.add_zero] at copy
    rw [done.memory, ← cur.outputPointer, copy, cur.stack, x_base]
  · have copy := copied_words48 s.mem (s.readReg64 .x20) s.sp 18 6 (by decide) (by decide)
    rw [done.memory, ← cur.outputPointer, copy, cur.stack, y_base]
  · have copy := copied_words48 s.mem (s.readReg64 .x20) s.sp 18 12 (by decide) (by decide)
    rw [done.memory, ← cur.outputPointer, copy, cur.stack, z_base]
  · intro p away
    apply done.outside
    change ¬(⟨s.readReg64 .x20, 144⟩ : Region).Contains p
    rw [cur.outputPointer]
    exact away

theorem emit_point {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s 0x1c0) (ctx : Context base c.cpu s) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ PointStored base c.cpu s out := by
  obtain ⟨out, run, result⟩ := emit_point_traced c cur ctx
  exact ⟨out, _, run, result⟩

def finiteStoreEvents (base : Address) (origin : State) :=
  copyOneEvents (base + 0x19c#64) (workingStack origin) (literalArea base .one).base (workingStack origin + 96#64) ++
    pointCopyEvents (base + 0x1c0#64) (workingStack origin) (origin.readReg64 .x1)

structure FiniteStored (base : Address) (origin before out : State) : Prop where
  cursor : Cursor base origin out ExitLane.success.offset
  context : Context base origin out
  x : readWords out.mem (output origin).base = readWords before.mem (xArea origin).base
  y : readWords out.mem ((output origin).base + 48#64) = readWords before.mem (yArea origin).base
  z : (readWords out.mem ((output origin).base + 96#64)).bytes =
    toLE 48 (2 ^ 384 % BlsFpNeg.modulus)
  preserved : ∀ p, ¬(output origin).Contains p → ¬(zArea origin).Contains p → out.mem.cells p = before.mem.cells p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4100000 in
theorem store_finite_traced {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s 0x19c) (ctx : Context base c.cpu s) :
    ∃ out, LinkedExecution (imageAt base) s (finiteStoreEvents base c.cpu) out ∧ FiniteStored base c.cpu s out := by
  have dest : copiedRegion (OneSite.dest .finiteZ s) 6 = zArea c.cpu := by
    change (⟨s.sp + 96#64, 48⟩ : Region) = ⟨(zArea c.cpu).base, 48⟩
    rw [cur.stack, z_base]
  have separated : (zArea c.cpu).Disjoint (literalArea base .one) := fun p ⟨a,b⟩ =>
    c.separated p (.inr (local_inside c 1232 48 (by decide) a)) (.inr (.inr ⟨.one, b⟩))
  obtain ⟨zWritten, one, z⟩ := store_one_traced c .finiteZ cur ctx (zArea c.cpu) dest
    (local_valid c 1232 48 (by decide)) separated
    (fun p h => ctx.write p (c.writeFrame p (local_inside c 1232 48 (by decide) h)))
  have zKeep (p : Address) (outside : ¬(frame c.cpu).Contains p) :
      zWritten.mem.cells p = s.mem.cells p := z.frame p (fun h => outside (local_inside c 1232 48 (by decide) h))
  have afterZ := ctx.advance one
    (fun p h => zKeep p (fun hit => c.separated p (.inr hit) (.inl h)))
    (fun p ⟨kind, h⟩ => zKeep p (fun hit => c.separated p (.inr hit) (.inr (.inr ⟨kind, h⟩))))
  obtain ⟨out, emit, stored⟩ := emit_point_traced c z.cursor afterZ
  have copied := afterZ.advance emit
    (fun p h => stored.outside p (fun hit => c.separated p (.inl hit) (.inl h)))
    (fun p ⟨kind, h⟩ => stored.outside p (fun hit => c.separated p (.inl hit) (.inr (.inr ⟨kind, h⟩))))
  have x := words_of_same_cells (xArea c.cpu) (local_valid c 1136 48 (by decide)) (Nat.le_refl 48)
    (fun p h => z.frame p (fun hit => local_disjoint c 1136 48 1232 48 (by decide) (by decide) p ⟨h, hit⟩))
  have y := words_of_same_cells (yArea c.cpu) (local_valid c 1184 48 (by decide)) (Nat.le_refl 48)
    (fun p h => z.frame p (fun hit => local_disjoint c 1184 48 1232 48 (by decide) (by decide) p ⟨h, hit⟩))
  have path := one.append emit
  have destEq : OneSite.dest .finiteZ s = workingStack c.cpu + 96#64 := by
    change s.sp + 96#64 = _
    rw [cur.stack]
  rw [cur.pc, cur.stack, destEq, z.cursor.pc, z.cursor.stack, z.cursor.outputPointer] at path
  refine ⟨out, path, ⟨stored.cursor, copied, stored.x.trans x, stored.y.trans y, ?_, ?_⟩⟩
  · rw [stored.z, ← toLE_ofLE (readWords zWritten.mem (zArea c.cpu).base).bytes, ofLE_words, z.value]
  · intro p outArea outZ
    exact (stored.outside p outArea).trans (z.frame p outZ)

theorem store_finite {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s 0x19c) (ctx : Context base c.cpu s) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ FiniteStored base c.cpu s out := by
  obtain ⟨out, run, result⟩ := store_finite_traced c cur ctx
  exact ⟨out, _, run, result⟩

end Crypto.BlsG1Uncompress.ARM64
