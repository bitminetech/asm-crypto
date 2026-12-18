import Proofs.BlsSimpleSwu.ARMFirstCopy
import Proofs.BlsSimpleSwu.ARMSignGeometry

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_read caller_region_write runDecoded InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsG2Add.ARM64 (CopyReady)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256.ARM64 (frameMem)

variable {base : Address} {s t : State} {off : Nat}

def readPoint (m : Arm64.Memory) (addr : Address) : Point :=
  (readPair m addr,readPair m (addr + 96#64))

structure OutputState (base : Address) (origin current : State) (off : Nat) : Prop where
  cursor : Cursor base origin current off
  context : Context base origin current
  saved : ∀ p, (saveArea origin).Contains p → current.mem.cells p = (frameMem origin 96#64).cells p
  frame : ∀ p, ¬(frame origin).Contains p → ¬(output origin).Contains p → current.mem.cells p = origin.mem.cells p

def OutputOnly (origin s t : State) : Prop :=
  ∀ p, ¬(output origin).Contains p → t.mem.cells p = s.mem.cells p

theorem OutputOnly.inFrame (c : Invocation base) (h : OutputOnly c.cpu s t) :
    ∀ p, (frame c.cpu).Contains p → t.mem.cells p = s.mem.cells p :=
  fun p a => h p (fun b => c.stackOutput p ⟨a,b⟩)

theorem OutputOnly.work (c : Invocation base) (h : OutputOnly c.cpu s t) (i : Fin 9) :
    read (layout base c.cpu) t.mem (.work i) = read (layout base c.cpu) s.mem (.work i) := by
  have valid := Operand.valid (layout_valid c) (.work i)
  rw [Operand.area] at valid
  apply congrArg BlsFp2Add.Coefficients.values
  apply read_pair_same valid
  intro p hit
  apply h.inFrame c p
  apply slot_inside c i
  rw [Operand.area]; exact hit

theorem OutputOnly.advance (c : Invocation base) (h : OutputOnly c.cpu s t) (ctx : Context base c.cpu s)
    {ev : List InstructionObservation} (path : LinkedExecution (imageAt base) s ev t) :
    Context base c.cpu t :=
  ctx.advance path (fun p hit => h p (fun dst => c.separated p (.inl dst) (.inl hit)))
    (fun p ⟨k,hit⟩ => h p (fun dst => c.separated p (.inl dst) (.inr (.inr ⟨k,hit⟩))))

theorem OutputOnly.save (c : Invocation base) (h : OutputOnly c.cpu s t) (p : Address)
    (held : (saveArea c.cpu).Contains p) : t.mem.cells p = s.mem.cells p :=
  h.inFrame c p (local_inside c 2336 96 (by decide) held)

theorem point_copy_ready (c : Invocation base) (h : LocalState base c.cpu s 480) :
    CopyReady s (s.sp + 480) (s.readReg64 .x19) 12 := by
  have src : copiedRegion (s.sp + 480) (2*12) = scratch c.cpu 480 192 := by
    change Region.mk (s.sp + 480) 192 = Region.mk (scratch c.cpu 480 192).base 192
    rw [h.cursor.stack,scratch_base]; rfl
  have dst : copiedRegion (s.readReg64 .x19) (2*12) = output c.cpu := by
    change Region.mk (s.readReg64 .x19) 192 = _
    rw [h.cursor.outputPointer]; rfl
  have valid := local_valid c 1936 192 (by decide)
  refine ⟨src.symm ▸ valid,dst.symm ▸ c.outputValid,?_,?_,?_⟩
  · rw [src,dst]
    exact fun p hit => c.stackOutput p ⟨local_inside c 1936 192 (by decide) hit.2,hit.1⟩
  · intro i
    have read := caller_region_read _ _ valid
      (fun p m => h.context.read p (c.readFrame p (local_inside c 1936 192 (by decide) m)))
      (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 192; omega)
    rw [h.cursor.stack,← show (scratch c.cpu 480 192).base = workingStack c.cpu + 480 from scratch_base _ _ _]
    exact read
  · intro i
    rw [h.cursor.outputPointer]
    exact caller_region_write _ _ c.outputValid (fun p m => h.context.write p (c.writeOutput p m)) _ _
      (by change 8 * i.val + 8 ≤ 192; omega)

theorem emit_point (c : Invocation base) (h : LocalState base c.cpu s 480) :
    ∃ out, LinkedExecution (imageAt base) s
        (pointCopyEvents (base + 480) (workingStack c.cpu) (output c.cpu).base) out ∧
      OutputState base c.cpu out 584 ∧ OutputOnly c.cpu s out ∧
      readPoint out.mem (output c.cpu).base =
        (read (layout base c.cpu) s.mem (.work 5),read (layout base c.cpu) s.mem (.work 6)) := by
  let out := runDecoded (slice 480 584) s
  have ready := point_copy_ready c h
  have done := copy_point s ready
  obtain ⟨_, replay, run⟩ := wrapper_segment point_copy_checked h.cursor.pc (h.context.loaded .wrapper)
    (done.live.trans h.cursor.live)
  have seen := (Crypto.BlsG2Neg.ARM64.replay_observes replay).trans (point_observations s ready)
  rw [seen,h.cursor.pc,h.cursor.stack,h.cursor.outputPointer] at run
  have saved := decoded_register_frame copySaved (slice 480 584) s (by decide +kernel)
  have keep : OutputOnly c.cpu s out := by
    intro p away
    apply done.outside
    rw [h.cursor.outputPointer]
    exact away
  refine ⟨out,run,⟨⟨?_,done.stack.trans h.cursor.stack,(saved.regs 19 (by decide)).trans h.cursor.outputPointer,
    (saved.regs 20 (by decide)).trans h.cursor.inputPointer,(saved.regs 21 (by decide)).trans h.cursor.table,
    done.live.trans h.cursor.live⟩,keep.advance c h.context run,
    fun p hit => (keep.save c p hit).trans (h.saved p hit),
    fun p off away => (keep p away).trans (h.frame p off)⟩,keep,?_⟩
  · rw [done.pc,h.cursor.pc,BitVec.add_assoc]; rfl
  · rw [done.memory,h.cursor.outputPointer,h.cursor.stack,readPoint,readPair,readPair]
    rw [copied_first _ _ _ 24 (by decide) (by decide),copied_second,BitVec.add_assoc]
    rfl

#print axioms OutputOnly.inFrame
#print axioms OutputOnly.work
#print axioms OutputOnly.advance
#print axioms OutputOnly.save
#print axioms point_copy_ready
#print axioms emit_point

end Crypto.BlsSimpleSwu.ARM64
