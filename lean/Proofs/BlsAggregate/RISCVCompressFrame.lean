import Proofs.BlsG2Compress.RISCVNative

set_option maxRecDepth 22000
set_option maxHeartbeats 3400000
namespace Crypto.BlsG2Compress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (observations_length)
open Crypto.ARM64.Imported (cells_write8_outside)

structure StrongResult {base : Addr} (c : Invocation base) (out : CPU) : Prop extends Result c out where
  unchanged : ∀ p, ¬(scope base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

theorem aggregate_frame {base : Addr} (c : Invocation base) {s : CPU} (body : BodyResult c s)
    (p : Addr) (away : ¬(scope base c.cpu).exclusive p) :
    (returned (emitted s)).mem.cells p = c.cpu.mem.cells p := by
  have dest : (output c.cpu).Contains (output c.cpu).base :=
    ⟨by omega, by change (output c.cpu).base.toNat < (output c.cpu).base.toNat + 96; omega⟩
  have different : p ≠ (output c.cpu).base := fun h => away (.inl (h.symm ▸ dest))
  have mem : (returned (emitted s)).mem = (emitted s).mem := by
    have h : returned (emitted s) =
        Crypto.Poly1305.RISCV64.execute (Crypto.Poly1305.RISCV64.callerLeave 208) (statusWritten (emitted s)) := by
      unfold returned
      rw [show finish = [insn (.addi 10 0 0) 2] ++
        (Crypto.Poly1305.RISCV64.callerLeave 208).map Crypto.AES128CTR.RISCV64.Op.core from rfl,
        execute_append,lift_execute]
      rfl
    rw [h,Crypto.Poly1305.RISCV64.caller_return_memory,status_effect]
    rfl
  rw [mem,(emit_effect s).memory,body.cursor.output,cells_write8_outside _ _ _ _ different]
  exact body.unchanged p away

theorem pair_with_frame {base : Addr} (a b : Invocation base) (pub : SamePublic a.cpu b.cpu) :
    ∃ s t events, events.length ≤ instructionBound ∧ Native a a.cpu events s ∧ Native b b.cpu events t ∧
      StrongResult a s ∧ StrongResult b t := by
  obtain ⟨p,q,aff,affBound,affA,affB,firstA,firstB,ctxA,ctxB⟩ := affine_pair a b pub
  obtain ⟨pH,qH,pL,qL,high,low,highA,highB,lowA,lowB⟩ := through_bytes a b pub firstA firstB ctxA ctxB
  have ya := lowA.facts.keeps_y.trans highA.facts.keeps_y
  have yb := lowB.facts.keeps_y.trans highB.facts.keeps_y
  have la := affine_encoding firstA
  have rb := affine_encoding firstB
  obtain ⟨s,t,sign,signA,signB⟩ := sign_pair a b pub lowA.facts.cursor lowB.facts.cursor lowA.context lowB.context
    (by rw [ya]; exact la.2.1) (by rw [yb]; exact rb.2.1)
    (by rw [ya]; exact la.2.2.2.2) (by rw [yb]; exact rb.2.2.2.2)
  have bodyA := body_result a firstA highA.facts lowA.facts signA.facts
  have bodyB := body_result b firstB highB.facts lowB.facts signB.facts
  obtain ⟨endA, resultA⟩ := serial_tail a bodyA signA.finalContext
  obtain ⟨endB, resultB⟩ := serial_tail b bodyB signB.finalContext
  have left := (((((front_native a).append (.affine affA)).append (highA.native ctxA)).append
    (lowA.native highA.context)).append (signA.native lowA.context)).append (.wrapper signA.finalContext endA)
  have right := (((((front_native b).append (.affine affB)).append (highB.native ctxB)).append
    (lowB.native highB.context)).append (signB.native lowB.context)).append (.wrapper signB.finalContext endB)
  rw [← front_public a b pub,
    ← call_public .toHigh (firstA.cursor.pc.trans firstB.cursor.pc.symm),
    ← call_public .toLow (highA.facts.cursor.pc.trans highB.facts.cursor.pc.symm),
    ← call_public .signBit (lowA.facts.cursor.pc.trans lowB.facts.cursor.pc.symm),
    ← tail_public pub bodyA bodyB] at right
  have hiBound := highA.count
  have loBound := lowA.count
  have signBound := signA.bound
  refine ⟨_,_,_,?_,left,right,⟨resultA,aggregate_frame a bodyA⟩,⟨resultB,aggregate_frame b bodyB⟩⟩
  simp only [instructionBound, frontEvents, headEvents, tailEvents, List.length_append, observations_length]
  omega

#print axioms aggregate_frame
#print axioms pair_with_frame

end Crypto.BlsG2Compress.RISCV64
