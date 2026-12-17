import Proofs.KzgFk20.X86PadReplay
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (pointSlot)
variable {r : Request} {f : Stack} {base : BitVec 64} {e : Nat}

structure Held (r : Request) (f : Stack) (s : Cpu) : Prop where
  stack : s.regs.get .rsp = f.low
  live : s.ms = none
  settings : s.regs.get .rbx = r.settings
  coeff : s.regs.get .rbp = r.coeff
  work : s.regs.get .r12 = r.work
  result : s.regs.get .r13 = r.result
  proofs : s.regs.get .r14 = r.proofs

structure Working (r : Request) (f : Stack) (s : Cpu) : Prop extends Held r f s where
  points : True

structure Iteration (r : Request) (f : Stack) (base : BitVec 64) (off e : Nat) (s : Cpu) : Prop
    extends Working r f s where
  pc : s.rip = base + word off
  index : s.regs.get .r15 = word e

theorem Held.shiftStart (h : Held r f s) (hp : s.rip = base + word 51) :
    Iteration r f base 57 1 (execute shiftStart s) ∧ (execute shiftStart s).mem = s.mem := by
  obtain ⟨pos,mem,stack,live,settings,coeff,work,result,proofs,idx⟩ := shiftStart_effect s h.live
  refine ⟨⟨⟨⟨stack.trans h.stack,live,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,?_⟩,?_,idx⟩,mem⟩
  · exact trivial
  · rw [pos,hp,BitVec.add_assoc];rfl

theorem Working.padStart (h : Working r f s) (hp : s.rip = base + word 170) :
    Iteration r f base 176 63 (execute padStart s) ∧ (execute padStart s).mem = s.mem := by
  obtain ⟨pos,mem,stack,live,settings,coeff,work,result,proofs,idx⟩ := padStart_effect s h.live
  refine ⟨⟨⟨⟨stack.trans h.stack,live,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,?_⟩,?_,idx⟩,mem⟩
  · exact trivial
  · rw [pos,hp,BitVec.add_assoc];rfl

theorem Working.proofStart (h : Working r f s) (hp : s.rip = base + word 447) :
    Iteration r f base 450 0 (execute proofStart s) ∧ (execute proofStart s).mem = s.mem := by
  obtain ⟨pos,mem,stack,live,settings,coeff,work,result,proofs,idx⟩ := proofStart_effect s h.live
  refine ⟨⟨⟨⟨stack.trans h.stack,live,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,?_⟩,?_,idx⟩,mem⟩
  · exact trivial
  · rw [pos,hp,BitVec.add_assoc];rfl

theorem Iteration.linearNext (h : Iteration r f base 160 e s) (he : e < 64)
    (ok : canonical (base + word 57) = true) :
    Iteration r f base (if e+1 < 64 then 57 else 170) (e+1) (execute linearNext s) ∧
      (execute linearNext s).mem = s.mem := by
  obtain ⟨live,mem,pos,stack,settings,coeff,work,result,proofs,idx⟩ := linearNext_effect s h.live (by rw [h.pc,BitVec.add_assoc];exact ok)
  refine ⟨⟨⟨⟨stack.trans h.stack,live,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,trivial⟩,?_,?_⟩,mem⟩
  · have test : word e + 1#64 < 64#64 ↔ e+1 < 64 := loop_branch (by omega) (by decide)
    rw [pos,h.pc,h.index,if_congr test rfl rfl,BitVec.add_assoc]
    split <;> rfl
  · rw [idx,h.index,word_next]

theorem Iteration.padNext (h : Iteration r f base 352 e s) (he : e < 128)
    (ok : canonical (base + word 176) = true) :
    Iteration r f base (if e+1 < 128 then 176 else 369) (e+1) (execute padNext s) ∧
      (execute padNext s).mem = s.mem := by
  obtain ⟨live,mem,pos,stack,settings,coeff,work,result,proofs,idx⟩ := padNext_effect s h.live (by rw [h.pc,BitVec.add_assoc];exact ok)
  refine ⟨⟨⟨⟨stack.trans h.stack,live,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,trivial⟩,?_,?_⟩,mem⟩
  · have test : word e + 1#64 < 128#64 ↔ e+1 < 128 := loop_branch (by omega) (by decide)
    rw [pos,h.pc,h.index,if_congr test rfl rfl,BitVec.add_assoc]
    split <;> rfl
  · rw [idx,h.index,word_next]

theorem Iteration.compressNext (h : Iteration r f base 477 e s) (he : e < 128)
    (ok : canonical (base + word 450) = true) :
    Iteration r f base (if e+1 < 128 then 450 else 490) (e+1) (execute compressNext s) ∧
      (execute compressNext s).mem = s.mem := by
  obtain ⟨live,mem,pos,stack,settings,coeff,work,result,proofs,idx⟩ := compressNext_effect s h.live (by rw [h.pc,BitVec.add_assoc];exact ok)
  refine ⟨⟨⟨⟨stack.trans h.stack,live,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,trivial⟩,?_,?_⟩,mem⟩
  · have test : word e + 1#64 < 128#64 ↔ e+1 < 128 := loop_branch (by omega) (by decide)
    rw [pos,h.pc,h.index,if_congr test rfl rfl,BitVec.add_assoc]
    split <;> rfl
  · rw [idx,h.index,word_next]

theorem Iteration.padded (h : Iteration r f base 176 e o)
    (a : AtWord o c s 12 6 176) : Iteration r f base 352 e s := by
  have k := a.kept
  refine ⟨⟨⟨k.r0.trans h.stack,k.live,k.r1.trans h.settings,k.r2.trans h.coeff,k.r3.trans h.work,k.r4.trans h.result,k.r5.trans h.proofs⟩,trivial⟩,?_,k.r6.trans h.index⟩
  rw [a.pc,h.pc,BitVec.add_assoc];rfl

theorem Iteration.padEntry (h : Iteration r f base 176 e s)
    (mem : (byteView s.mem) = c.mem) (dest : c.dest = (pointSlot r.points e).base)
    (src : c.src = base + word 5736) : PadEntry s c := by
  refine ⟨mem,?_,?_,h.live⟩
  · rw [dest,h.work,h.index,point_next]
  · rw [src,h.pc,BitVec.add_assoc];rfl

#print axioms Iteration.padNext

end Crypto.Kzg.Fk20.X86_64
