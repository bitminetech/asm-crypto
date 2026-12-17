import Proofs.KzgFk20.RISCVPadReplay
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {c : Pad} {i j k off : Nat}
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (pointSlot)
variable {r : Request} {f : Stack} {base : BitVec 64} {e : Nat}

structure Held (r : Request) (f : Stack) (s : CPU) : Prop where
  stack : s.reg 2#5 = f.low
  live : True
  settings : s.reg 9#5 = r.settings
  coeff : s.reg 18#5 = r.coeff
  work : s.reg 19#5 = r.work
  result : s.reg 20#5 = r.result
  proofs : s.reg 21#5 = r.proofs

structure Working (r : Request) (f : Stack) (s : CPU) : Prop extends Held r f s where
  points : s.reg 22#5 = r.points.base

structure Iteration (r : Request) (f : Stack) (base : BitVec 64) (off e : Nat) (s : CPU) : Prop
    extends Working r f s where
  pc : s.pc = base + word off
  index : s.reg 23#5 = word e

theorem Held.shiftStart (h : Held r f s) (hp : s.pc = base + word 54) :
    Iteration r f base 64 1 (execute shiftStart s) ∧ (execute shiftStart s).mem = s.mem := by
  obtain ⟨pos,mem,stack,live,settings,coeff,work,result,proofs,points,idx⟩ := shiftStart_effect s
  refine ⟨⟨⟨⟨stack.trans h.stack,trivial,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,?_⟩,?_,idx⟩,mem⟩
  · exact by rw [points,h.work];rfl
  · rw [pos,hp,BitVec.add_assoc];rfl

theorem Working.padStart (h : Working r f s) (hp : s.pc = base + word 154) :
    Iteration r f base 158 63 (execute padStart s) ∧ (execute padStart s).mem = s.mem := by
  obtain ⟨pos,mem,stack,live,settings,coeff,work,result,proofs,points,idx⟩ := padStart_effect s
  refine ⟨⟨⟨⟨stack.trans h.stack,trivial,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,?_⟩,?_,idx⟩,mem⟩
  · exact points.trans h.points
  · rw [pos,hp,BitVec.add_assoc];rfl

theorem Working.proofStart (h : Working r f s) (hp : s.pc = base + word 340) :
    Iteration r f base 342 0 (execute proofStart s) ∧ (execute proofStart s).mem = s.mem := by
  obtain ⟨pos,mem,stack,live,settings,coeff,work,result,proofs,points,idx⟩ := proofStart_effect s
  refine ⟨⟨⟨⟨stack.trans h.stack,trivial,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,?_⟩,?_,idx⟩,mem⟩
  · exact points.trans h.points
  · rw [pos,hp,BitVec.add_assoc];rfl

theorem Iteration.linearNext (h : Iteration r f base 144 e s) (he : e < 64) :
    Iteration r f base (if e+1 < 64 then 64 else 154) (e+1) (execute linearNext s) ∧
      (execute linearNext s).mem = s.mem := by
  obtain ⟨mem,pos,stack,_,settings,coeff,work,result,proofs,points,idx,_,_,_,_⟩ := linearNext_effect s
  refine ⟨⟨⟨⟨stack.trans h.stack,trivial,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,points.trans h.points⟩,?_,?_⟩,mem⟩
  · have test : word e + 1#64 < 64#64 ↔ e+1 < 64 := loop_branch (by omega) (by decide)
    rw [pos,h.pc,h.index,if_congr test rfl rfl,BitVec.add_assoc]
    split <;> rfl
  · rw [idx,h.index,word_next]

theorem Iteration.padNext (h : Iteration r f base 256 e s) (he : e < 128) :
    Iteration r f base (if e+1 < 128 then 158 else 266) (e+1) (execute padNext s) ∧
      (execute padNext s).mem = s.mem := by
  obtain ⟨mem,pos,stack,_,settings,coeff,work,result,proofs,points,idx,_,_,_,_⟩ := padNext_effect s
  refine ⟨⟨⟨⟨stack.trans h.stack,trivial,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,points.trans h.points⟩,?_,?_⟩,mem⟩
  · have test : word e + 1#64 < 128#64 ↔ e+1 < 128 := loop_branch (by omega) (by decide)
    rw [pos,h.pc,h.index,if_congr test rfl rfl,BitVec.add_assoc]
    split <;> rfl
  · rw [idx,h.index,word_next]

theorem Iteration.compressNext (h : Iteration r f base 366 e s) (he : e < 128) :
    Iteration r f base (if e+1 < 128 then 342 else 376) (e+1) (execute compressNext s) ∧
      (execute compressNext s).mem = s.mem := by
  obtain ⟨mem,pos,stack,_,settings,coeff,work,result,proofs,points,idx,_,_,_,_⟩ := compressNext_effect s
  refine ⟨⟨⟨⟨stack.trans h.stack,trivial,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,points.trans h.points⟩,?_,?_⟩,mem⟩
  · have test : word e + 1#64 < 128#64 ↔ e+1 < 128 := loop_branch (by omega) (by decide)
    rw [pos,h.pc,h.index,if_congr test rfl rfl,BitVec.add_assoc]
    split <;> rfl
  · rw [idx,h.index,word_next]

theorem Iteration.padded (h : Iteration r f base 158 e o)
    (a : AtWord o c s 12 6 98) : Iteration r f base 256 e s := by
  have k := a.kept
  refine ⟨⟨⟨k.r0.trans h.stack,trivial,k.r2.trans h.settings,k.r3.trans h.coeff,k.r4.trans h.work,k.r5.trans h.result,k.r6.trans h.proofs⟩,k.r7.trans h.points⟩,?_,k.r8.trans h.index⟩
  rw [a.pc,h.pc,BitVec.add_assoc];rfl

theorem Iteration.padEntry (h : Iteration r f base 158 e s)
    (mem : s.mem = c.mem) (dest : c.dest = (pointSlot r.points e).base)
    (src : c.src = base + word 4336) : PadEntry s c := by
  refine ⟨mem,?_,?_⟩
  · rw [dest,h.points,h.index,BitVec.add_comm,point_offset]
  · rw [src,h.pc,BitVec.add_assoc];rfl

#print axioms Iteration.padNext

end Crypto.Kzg.Fk20.RISCV64
