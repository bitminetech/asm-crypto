import Proofs.KzgFk20.ARMPadReplay
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {c : Pad} {i j k off : Nat}
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (pointSlot)
variable {r : Request} {f : Stack} {base : BitVec 64} {e : Nat}

structure Held (r : Request) (f : Stack) (s : State) : Prop where
  stack : s.sp = f.low
  live : s.status = .Running
  settings : s.readReg64 .x19 = r.settings
  coeff : s.readReg64 .x20 = r.coeff
  work : s.readReg64 .x21 = r.work
  result : s.readReg64 .x22 = r.result
  proofs : s.readReg64 .x23 = r.proofs

structure Working (r : Request) (f : Stack) (s : State) : Prop extends Held r f s where
  points : s.readReg64 .x24 = r.points.base

structure Iteration (r : Request) (f : Stack) (base : BitVec 64) (off e : Nat) (s : State) : Prop
    extends Working r f s where
  pc : s.pc = base + word off
  index : s.readReg64 .x25 = word e

theorem Held.shiftStart (h : Held r f s) (hp : s.pc = base + word 68) :
    Iteration r f base 80 1 (runDecoded shiftStart s) ∧ (runDecoded shiftStart s).mem = s.mem := by
  obtain ⟨pos,mem,stack,live,settings,coeff,work,result,proofs,points,idx⟩ := shiftStart_effect s
  refine ⟨⟨⟨⟨stack.trans h.stack,live.trans h.live,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,?_⟩,?_,idx⟩,mem⟩
  · exact by rw [points,h.work];rfl
  · rw [pos,hp,BitVec.add_assoc];rfl

theorem Working.padStart (h : Working r f s) (hp : s.pc = base + word 168) :
    Iteration r f base 172 63 (runDecoded padStart s) ∧ (runDecoded padStart s).mem = s.mem := by
  obtain ⟨pos,mem,stack,live,settings,coeff,work,result,proofs,points,idx⟩ := padStart_effect s
  refine ⟨⟨⟨⟨stack.trans h.stack,live.trans h.live,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,?_⟩,?_,idx⟩,mem⟩
  · exact points.trans h.points
  · rw [pos,hp,BitVec.add_assoc];rfl

theorem Working.proofStart (h : Working r f s) (hp : s.pc = base + word 336) :
    Iteration r f base 340 0 (runDecoded proofStart s) ∧ (runDecoded proofStart s).mem = s.mem := by
  obtain ⟨pos,mem,stack,live,settings,coeff,work,result,proofs,points,idx⟩ := proofStart_effect s
  refine ⟨⟨⟨⟨stack.trans h.stack,live.trans h.live,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,?_⟩,?_,idx⟩,mem⟩
  · exact points.trans h.points
  · rw [pos,hp,BitVec.add_assoc];rfl

theorem Iteration.linearNext (h : Iteration r f base 156 e s) (he : e < 64) :
    Iteration r f base (if e+1 < 64 then 80 else 168) (e+1) (runDecoded linearNext s) ∧
      (runDecoded linearNext s).mem = s.mem := by
  obtain ⟨live,stack,mem,pos,settings,coeff,work,result,proofs,points,idx,_,_,_,_,_⟩ := linearNext_effect s
  refine ⟨⟨⟨⟨stack.trans h.stack,live.trans h.live,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,points.trans h.points⟩,?_,?_⟩,mem⟩
  · have test : word e + 1#64 < 64#64 ↔ e+1 < 64 := loop_branch (by omega) (by decide)
    rw [pos,h.pc,h.index,if_congr test rfl rfl,BitVec.add_assoc]
    split <;> rfl
  · rw [idx,h.index,word_next]

theorem Iteration.padNext (h : Iteration r f base 268 e s) (he : e < 128) :
    Iteration r f base (if e+1 < 128 then 172 else 280) (e+1) (runDecoded padNext s) ∧
      (runDecoded padNext s).mem = s.mem := by
  obtain ⟨live,stack,mem,pos,settings,coeff,work,result,proofs,points,idx,_,_,_,_,_⟩ := padNext_effect s
  refine ⟨⟨⟨⟨stack.trans h.stack,live.trans h.live,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,points.trans h.points⟩,?_,?_⟩,mem⟩
  · have test : word e + 1#64 < 128#64 ↔ e+1 < 128 := loop_branch (by omega) (by decide)
    rw [pos,h.pc,h.index,if_congr test rfl rfl,BitVec.add_assoc]
    split <;> rfl
  · rw [idx,h.index,word_next]

theorem Iteration.compressNext (h : Iteration r f base 360 e s) (he : e < 128) :
    Iteration r f base (if e+1 < 128 then 340 else 372) (e+1) (runDecoded compressNext s) ∧
      (runDecoded compressNext s).mem = s.mem := by
  obtain ⟨live,stack,mem,pos,settings,coeff,work,result,proofs,points,idx,_,_,_,_,_⟩ := compressNext_effect s
  refine ⟨⟨⟨⟨stack.trans h.stack,live.trans h.live,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,points.trans h.points⟩,?_,?_⟩,mem⟩
  · have test : word e + 1#64 < 128#64 ↔ e+1 < 128 := loop_branch (by omega) (by decide)
    rw [pos,h.pc,h.index,if_congr test rfl rfl,BitVec.add_assoc]
    split <;> rfl
  · rw [idx,h.index,word_next]

theorem Iteration.padded (h : Iteration r f base 172 e o)
    (a : AtWord o c s 12 6 96) : Iteration r f base 268 e s := by
  have k := a.kept
  refine ⟨⟨⟨k.r0.trans h.stack,k.r1.trans h.live,k.r2.trans h.settings,k.r3.trans h.coeff,k.r4.trans h.work,k.r5.trans h.result,k.r6.trans h.proofs⟩,k.r7.trans h.points⟩,?_,k.r8.trans h.index⟩
  rw [a.pc,h.pc,BitVec.add_assoc];rfl

theorem Iteration.padEntry (h : Iteration r f base 172 e s)
    (mem : s.mem = c.mem) (dest : c.dest = (pointSlot r.points e).base)
    (src : c.src = base + word 6304) : PadEntry s c := by
  refine ⟨mem,?_,?_⟩
  · rw [dest,h.points,h.index,point_offset]
  · rw [src,h.pc,BitVec.add_assoc];rfl

#print axioms Iteration.padNext

end Crypto.Kzg.Fk20.ARM64
