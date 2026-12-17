import Proofs.KzgG1Lincomb.Buffers
import Proofs.KzgG1Lincomb.RISCVAdvance

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)

variable {s t : CPU} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


open Crypto.Kzg.G1Fft (wordAt Copied HasPoint same_point)
open Crypto.Kzg.BatchInverse (Outside slot)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open EthLib.Cryptography.Bls (G1)

namespace Session
variable {w : Session} {b b' : Bool} {i l off k : Nat} {S T U : States} {a : Family w}

structure InitStartStep (w : Session) (b : Bool) (s t : CPU) : Prop
    extends w.Quiet b s t 78 where
  path : w.Parent b s (observations initStart s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 11#5
  literal : t.reg 28#5 = s.pc + 5702#64
  zero : t.reg 5#5 = 0#64

theorem Here.initStart_step (h : w.Here b s 66) (z : w.Shared) :
    w.InitStartStep b s (execute initStart s) := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,literal,zero⟩ := initStart_effect s
  have path := h.active.ready.path fragments.initStartOK h.pc (initStart_grants)
  have active := h.active.same path memory
  have location : (execute initStart s).pc = w.base + word 78 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars,
    literal,
    zero⟩

theorem Family.doInitStart (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 66) :
    ∃ T, a.Travel S T 4 ∧ ∀ b, w.InitStartStep b (S b) (T b) := by
  have next (b : Bool) := (h b).initStart_step z
  have l := h false
  have r := h true
  have eq := initStart_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute initStart (S b))
    (events := fun b => observations initStart (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ClearStartStep (w : Session) (b : Bool) (s t : CPU) : Prop
    extends w.Quiet b s t 182 where
  path : w.Parent b s (observations clearStart s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = 1#64
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 25#5
  literal : t.reg 28#5 = s.pc + 5596#64

theorem Here.clearStart_step (h : w.Here b s 172) (z : w.Shared) :
    w.ClearStartStep b s (execute clearStart s) := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,literal⟩ := clearStart_effect s
  have path := h.active.ready.path fragments.clearStartOK h.pc (clearStart_grants)
  have active := h.active.same path memory
  have location : (execute clearStart s).pc = w.base + word 182 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars,
    literal⟩

theorem Family.doClearStart (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 172) :
    ∃ T, a.Travel S T 3 ∧ ∀ b, w.ClearStartStep b (S b) (T b) := by
  have next (b : Bool) := (h b).clearStart_step z
  have l := h false
  have r := h true
  have eq := clearStart_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute clearStart (S b))
    (events := fun b => observations clearStart (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ClearArgsStep (w : Session) (b : Bool) (s t : CPU) : Prop
    extends w.Quiet b s t 194 where
  path : w.Parent b s (observations clearArgs s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 25#5
  literal : t.reg 28#5 = s.reg 28#5
  target : t.reg 29#5 = s.reg 22#5 * 144#64 + s.reg 21#5
  zero : t.reg 5#5 = 0#64

theorem Here.clearArgs_step (h : w.Here b s 182) (z : w.Shared) :
    w.ClearArgsStep b s (execute clearArgs s) := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,literal,target,zero⟩ := clearArgs_effect s
  have path := h.active.ready.path fragments.clearArgsOK h.pc (clearArgs_grants)
  have active := h.active.same path memory
  have location : (execute clearArgs s).pc = w.base + word 194 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars,
    literal,
    target,
    zero⟩

theorem Family.doClearArgs (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 182) :
    ∃ T, a.Travel S T 4 ∧ ∀ b, w.ClearArgsStep b (S b) (T b) := by
  have next (b : Bool) := (h b).clearArgs_step z
  have l := h false
  have r := h true
  have eq := clearArgs_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute clearArgs (S b))
    (events := fun b => observations clearArgs (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ConvertArgsStep (w : Session) (b : Bool) (s t : CPU) : Prop
    extends w.Quiet b s t 122 where
  path : w.Parent b s (observations convertArgs s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 25#5
  first : t.reg 10#5 = s.reg 25#5 + (s.reg 22#5 <<< 5)
  second : t.reg 11#5 = s.reg 20#5 + (s.reg 22#5 <<< 5)

theorem Here.convertArgs_step (h : w.Here b s 110) (z : w.Shared) :
    w.ConvertArgsStep b s (execute convertArgs s) := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,first,second⟩ := convertArgs_effect s
  have path := h.active.ready.path fragments.convertArgsOK h.pc (convertArgs_grants)
  have active := h.active.same path memory
  have location : (execute convertArgs s).pc = w.base + word 122 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars,
    first,
    second⟩

theorem Family.doConvertArgs (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 110) :
    ∃ T, a.Travel S T 3 ∧ ∀ b, w.ConvertArgsStep b (S b) (T b) := by
  have next (b : Bool) := (h b).convertArgs_step z
  have l := h false
  have r := h true
  have eq := convertArgs_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute convertArgs (S b))
    (events := fun b => observations convertArgs (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure BucketArgsStep (w : Session) (b : Bool) (s t : CPU) : Prop
    extends w.Quiet b s t 268 where
  path : w.Parent b s (observations bucketArgs s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 6#5 * 144#64 + s.reg 21#5
  scalars : t.reg 25#5 = s.reg 25#5
  first : t.reg 10#5 = s.reg 6#5 * 144#64 + s.reg 21#5
  second : t.reg 11#5 = s.reg 22#5 * 144#64 + s.reg 18#5
  third : t.reg 12#5 = s.reg 21#5

theorem Here.bucketArgs_step (h : w.Here b s 248) (z : w.Shared) :
    w.BucketArgsStep b s (execute bucketArgs s) := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,first,second,third⟩ := bucketArgs_effect s
  have path := h.active.ready.path fragments.bucketArgsOK h.pc (bucketArgs_grants)
  have active := h.active.same path memory
  have location : (execute bucketArgs s).pc = w.base + word 268 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars,
    first,
    second,
    third⟩

theorem Family.doBucketArgs (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 248) :
    ∃ T, a.Travel S T 7 ∧ ∀ b, w.BucketArgsStep b (S b) (T b) := by
  have next (b : Bool) := (h b).bucketArgs_step z
  have l := h false
  have r := h true
  have eq := bucketArgs_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute bucketArgs (S b))
    (events := fun b => observations bucketArgs (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure RunningArgsStep (w : Session) (b : Bool) (s t : CPU) : Prop
    extends w.Quiet b s t 326 where
  path : w.Parent b s (observations runningArgs s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 25#5
  scalars : t.reg 25#5 = s.reg 25#5
  first : t.reg 10#5 = s.reg 25#5
  second : t.reg 11#5 = s.reg 22#5 * 144#64 + s.reg 21#5
  third : t.reg 12#5 = s.reg 21#5

theorem Here.runningArgs_step (h : w.Here b s 310) (z : w.Shared) :
    w.RunningArgsStep b s (execute runningArgs s) := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,first,second,third⟩ := runningArgs_effect s
  have path := h.active.ready.path fragments.runningArgsOK h.pc (runningArgs_grants)
  have active := h.active.same path memory
  have location : (execute runningArgs s).pc = w.base + word 326 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars,
    first,
    second,
    third⟩

theorem Family.doRunningArgs (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 310) :
    ∃ T, a.Travel S T 6 ∧ ∀ b, w.RunningArgsStep b (S b) (T b) := by
  have next (b : Bool) := (h b).runningArgs_step z
  have l := h false
  have r := h true
  have eq := runningArgs_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute runningArgs (S b))
    (events := fun b => observations runningArgs (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure PartialArgsStep (w : Session) (b : Bool) (s t : CPU) : Prop
    extends w.Quiet b s t 368 where
  path : w.Parent b s (observations partialArgs s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 25#5 + 144#64
  scalars : t.reg 25#5 = s.reg 25#5
  first : t.reg 10#5 = s.reg 25#5 + 144#64
  second : t.reg 11#5 = s.reg 25#5
  third : t.reg 12#5 = s.reg 21#5

theorem Here.partialArgs_step (h : w.Here b s 358) (z : w.Shared) :
    w.PartialArgsStep b s (execute partialArgs s) := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,first,second,third⟩ := partialArgs_effect s
  have path := h.active.ready.path fragments.partialArgsOK h.pc (partialArgs_grants)
  have active := h.active.same path memory
  have location : (execute partialArgs s).pc = w.base + word 368 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars,
    first,
    second,
    third⟩

theorem Family.doPartialArgs (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 358) :
    ∃ T, a.Travel S T 4 ∧ ∀ b, w.PartialArgsStep b (S b) (T b) := by
  have next (b : Bool) := (h b).partialArgs_step z
  have l := h false
  have r := h true
  have eq := partialArgs_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute partialArgs (S b))
    (events := fun b => observations partialArgs (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure TotalArgsStep (w : Session) (b : Bool) (s t : CPU) : Prop
    extends w.Quiet b s t 416 where
  path : w.Parent b s (observations totalArgs s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 9#5
  scalars : t.reg 25#5 = s.reg 25#5
  first : t.reg 10#5 = s.reg 9#5
  second : t.reg 11#5 = s.reg 25#5 + 144#64
  third : t.reg 12#5 = s.reg 21#5

theorem Here.totalArgs_step (h : w.Here b s 406) (z : w.Shared) :
    w.TotalArgsStep b s (execute totalArgs s) := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,first,second,third⟩ := totalArgs_effect s
  have path := h.active.ready.path fragments.totalArgsOK h.pc (totalArgs_grants)
  have active := h.active.same path memory
  have location : (execute totalArgs s).pc = w.base + word 416 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars,
    first,
    second,
    third⟩

theorem Family.doTotalArgs (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 406) :
    ∃ T, a.Travel S T 4 ∧ ∀ b, w.TotalArgsStep b (S b) (T b) := by
  have next (b : Bool) := (h b).totalArgs_step z
  have l := h false
  have r := h true
  have eq := totalArgs_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute totalArgs (S b))
    (events := fun b => observations totalArgs (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure TwiceArgsStep (w : Session) (b : Bool) (s t : CPU) : Prop
    extends w.Quiet b s t 464 where
  path : w.Parent b s (observations twiceArgs s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 9#5
  scalars : t.reg 25#5 = s.reg 25#5
  first : t.reg 10#5 = s.reg 9#5
  second : t.reg 11#5 = s.reg 9#5
  third : t.reg 12#5 = s.reg 21#5

theorem Here.twiceArgs_step (h : w.Here b s 456) (z : w.Shared) :
    w.TwiceArgsStep b s (execute twiceArgs s) := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,first,second,third⟩ := twiceArgs_effect s
  have path := h.active.ready.path fragments.twiceArgsOK h.pc (twiceArgs_grants)
  have active := h.active.same path memory
  have location : (execute twiceArgs s).pc = w.base + word 464 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars,
    first,
    second,
    third⟩

theorem Family.doTwiceArgs (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 456) :
    ∃ T, a.Travel S T 4 ∧ ∀ b, w.TwiceArgsStep b (S b) (T b) := by
  have next (b : Bool) := (h b).twiceArgs_step z
  have l := h false
  have r := h true
  have eq := twiceArgs_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute twiceArgs (S b))
    (events := fun b => observations twiceArgs (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure BucketCopyStep (w : Session) (b : Bool) (s t : CPU) : Prop
    extends w.Quiet b s t 274 where
  path : w.Parent b s (observations bucketCopy s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 25#5
  zero : t.reg 5#5 = 0#64

theorem Here.bucketCopy_step (h : w.Here b s 272) (z : w.Shared) :
    w.BucketCopyStep b s (execute bucketCopy s) := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,zero⟩ := bucketCopy_effect s
  have path := h.active.ready.path fragments.bucketCopyOK h.pc (bucketCopy_grants)
  have active := h.active.same path memory
  have location : (execute bucketCopy s).pc = w.base + word 274 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars,
    zero⟩

theorem Family.doBucketCopy (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 272) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.BucketCopyStep b (S b) (T b) := by
  have next (b : Bool) := (h b).bucketCopy_step z
  have l := h false
  have r := h true
  have eq := bucketCopy_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute bucketCopy (S b))
    (events := fun b => observations bucketCopy (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

end Session
end Crypto.Kzg.G1Lincomb.RISCV64
