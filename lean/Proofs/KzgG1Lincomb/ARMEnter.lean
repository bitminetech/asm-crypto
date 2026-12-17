import Proofs.KzgG1Lincomb.Buffers
import Proofs.KzgG1Lincomb.ARMAdvance

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {s t : State} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


open Crypto.Kzg.G1Fft (wordAt Copied HasPoint same_point)
open Crypto.Kzg.BatchInverse (Outside slot)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open EthLib.Cryptography.Bls (G1)

namespace Session
variable {w : Session} {b b' : Bool} {i l off k : Nat} {S T U : States} {a : Family w}

structure InitStartStep (w : Session) (b : Bool) (s t : State) : Prop
    extends w.Quiet b s t 88 where
  path : w.Parent b s (decodedEvents initStart s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = s.readReg64 .x24
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x1
  literal : t.readReg64 .x11 = s.pc + 6676#64
  zero : t.readReg64 .x9 = 0#64

theorem Here.initStart_step (h : w.Here b s 76) (z : w.Shared) :
    w.InitStartStep b s (runDecoded initStart s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,literal,zero⟩ := initStart_effect s
  have path := h.active.ready.path fragments.initStartOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded initStart s).pc = w.base + word 88 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars,
    literal,
    zero⟩

theorem Family.doInitStart (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 76) :
    ∃ T, a.Travel S T 3 ∧ ∀ b, w.InitStartStep b (S b) (T b) := by
  have next (b : Bool) := (h b).initStart_step z
  have l := h false
  have r := h true
  have eq := initStart_public (l.pcEq r) (l.spEq r.toCore)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded initStart (S b))
    (events := fun b => decodedEvents initStart (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ClearStartStep (w : Session) (b : Bool) (s t : State) : Prop
    extends w.Quiet b s t 196 where
  path : w.Parent b s (decodedEvents clearStart s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = 1#64
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x27
  literal : t.readReg64 .x11 = s.pc + 6564#64

theorem Here.clearStart_step (h : w.Here b s 188) (z : w.Shared) :
    w.ClearStartStep b s (runDecoded clearStart s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,literal⟩ := clearStart_effect s
  have path := h.active.ready.path fragments.clearStartOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded clearStart s).pc = w.base + word 196 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars,
    literal⟩

theorem Family.doClearStart (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 188) :
    ∃ T, a.Travel S T 2 ∧ ∀ b, w.ClearStartStep b (S b) (T b) := by
  have next (b : Bool) := (h b).clearStart_step z
  have l := h false
  have r := h true
  have eq := clearStart_public (l.pcEq r) (l.spEq r.toCore)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded clearStart (S b))
    (events := fun b => decodedEvents clearStart (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ClearArgsStep (w : Session) (b : Bool) (s t : State) : Prop
    extends w.Quiet b s t 208 where
  path : w.Parent b s (decodedEvents clearArgs s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = s.readReg64 .x24
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x27
  literal : t.readReg64 .x11 = s.readReg64 .x11
  target : t.readReg64 .x13 = s.readReg64 .x24 * 144#64 + s.readReg64 .x23
  zero : t.readReg64 .x9 = 0#64

theorem Here.clearArgs_step (h : w.Here b s 196) (z : w.Shared) :
    w.ClearArgsStep b s (runDecoded clearArgs s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,literal,target,zero⟩ := clearArgs_effect s
  have path := h.active.ready.path fragments.clearArgsOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded clearArgs s).pc = w.base + word 208 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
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

theorem Family.doClearArgs (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 196) :
    ∃ T, a.Travel S T 3 ∧ ∀ b, w.ClearArgsStep b (S b) (T b) := by
  have next (b : Bool) := (h b).clearArgs_step z
  have l := h false
  have r := h true
  have eq := clearArgs_public (l.pcEq r) (l.spEq r.toCore)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded clearArgs (S b))
    (events := fun b => decodedEvents clearArgs (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ConvertArgsStep (w : Session) (b : Bool) (s t : State) : Prop
    extends w.Quiet b s t 124 where
  path : w.Parent b s (decodedEvents convertArgs s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = s.readReg64 .x24
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x27
  first : t.readReg64 .x0 = s.readReg64 .x27 + (s.readReg64 .x24 <<< 5)
  second : t.readReg64 .x1 = s.readReg64 .x22 + (s.readReg64 .x24 <<< 5)

theorem Here.convertArgs_step (h : w.Here b s 116) (z : w.Shared) :
    w.ConvertArgsStep b s (runDecoded convertArgs s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,first,second⟩ := convertArgs_effect s
  have path := h.active.ready.path fragments.convertArgsOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded convertArgs s).pc = w.base + word 124 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars,
    first,
    second⟩

theorem Family.doConvertArgs (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 116) :
    ∃ T, a.Travel S T 2 ∧ ∀ b, w.ConvertArgsStep b (S b) (T b) := by
  have next (b : Bool) := (h b).convertArgs_step z
  have l := h false
  have r := h true
  have eq := convertArgs_public (l.pcEq r) (l.spEq r.toCore)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded convertArgs (S b))
    (events := fun b => decodedEvents convertArgs (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure BucketArgsStep (w : Session) (b : Bool) (s t : State) : Prop
    extends w.Quiet b s t 276 where
  path : w.Parent b s (decodedEvents bucketArgs s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = s.readReg64 .x24
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x10 * 144#64 + s.readReg64 .x23
  scalars : t.readReg64 .x27 = s.readReg64 .x27
  first : t.readReg64 .x0 = s.readReg64 .x10 * 144#64 + s.readReg64 .x23
  second : t.readReg64 .x1 = s.readReg64 .x24 * 144#64 + s.readReg64 .x20
  third : t.readReg64 .x2 = s.readReg64 .x23

theorem Here.bucketArgs_step (h : w.Here b s 256) (z : w.Shared) :
    w.BucketArgsStep b s (runDecoded bucketArgs s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,first,second,third⟩ := bucketArgs_effect s
  have path := h.active.ready.path fragments.bucketArgsOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded bucketArgs s).pc = w.base + word 276 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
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

theorem Family.doBucketArgs (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 256) :
    ∃ T, a.Travel S T 5 ∧ ∀ b, w.BucketArgsStep b (S b) (T b) := by
  have next (b : Bool) := (h b).bucketArgs_step z
  have l := h false
  have r := h true
  have eq := bucketArgs_public (l.pcEq r) (l.spEq r.toCore)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded bucketArgs (S b))
    (events := fun b => decodedEvents bucketArgs (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure RunningArgsStep (w : Session) (b : Bool) (s t : State) : Prop
    extends w.Quiet b s t 340 where
  path : w.Parent b s (decodedEvents runningArgs s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = s.readReg64 .x24
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x27
  scalars : t.readReg64 .x27 = s.readReg64 .x27
  first : t.readReg64 .x0 = s.readReg64 .x27
  second : t.readReg64 .x1 = s.readReg64 .x24 * 144#64 + s.readReg64 .x23
  third : t.readReg64 .x2 = s.readReg64 .x23

theorem Here.runningArgs_step (h : w.Here b s 320) (z : w.Shared) :
    w.RunningArgsStep b s (runDecoded runningArgs s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,first,second,third⟩ := runningArgs_effect s
  have path := h.active.ready.path fragments.runningArgsOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded runningArgs s).pc = w.base + word 340 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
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

theorem Family.doRunningArgs (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 320) :
    ∃ T, a.Travel S T 5 ∧ ∀ b, w.RunningArgsStep b (S b) (T b) := by
  have next (b : Bool) := (h b).runningArgs_step z
  have l := h false
  have r := h true
  have eq := runningArgs_public (l.pcEq r) (l.spEq r.toCore)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded runningArgs (S b))
    (events := fun b => decodedEvents runningArgs (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure PartialArgsStep (w : Session) (b : Bool) (s t : State) : Prop
    extends w.Quiet b s t 384 where
  path : w.Parent b s (decodedEvents partialArgs s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = s.readReg64 .x24
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x27 + 144#64
  scalars : t.readReg64 .x27 = s.readReg64 .x27
  first : t.readReg64 .x0 = s.readReg64 .x27 + 144#64
  second : t.readReg64 .x1 = s.readReg64 .x27
  third : t.readReg64 .x2 = s.readReg64 .x23

theorem Here.partialArgs_step (h : w.Here b s 368) (z : w.Shared) :
    w.PartialArgsStep b s (runDecoded partialArgs s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,first,second,third⟩ := partialArgs_effect s
  have path := h.active.ready.path fragments.partialArgsOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded partialArgs s).pc = w.base + word 384 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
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

theorem Family.doPartialArgs (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 368) :
    ∃ T, a.Travel S T 4 ∧ ∀ b, w.PartialArgsStep b (S b) (T b) := by
  have next (b : Bool) := (h b).partialArgs_step z
  have l := h false
  have r := h true
  have eq := partialArgs_public (l.pcEq r) (l.spEq r.toCore)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded partialArgs (S b))
    (events := fun b => decodedEvents partialArgs (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure TotalArgsStep (w : Session) (b : Bool) (s t : State) : Prop
    extends w.Quiet b s t 436 where
  path : w.Parent b s (decodedEvents totalArgs s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = s.readReg64 .x24
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x19
  scalars : t.readReg64 .x27 = s.readReg64 .x27
  first : t.readReg64 .x0 = s.readReg64 .x19
  second : t.readReg64 .x1 = s.readReg64 .x27 + 144#64
  third : t.readReg64 .x2 = s.readReg64 .x23

theorem Here.totalArgs_step (h : w.Here b s 420) (z : w.Shared) :
    w.TotalArgsStep b s (runDecoded totalArgs s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,first,second,third⟩ := totalArgs_effect s
  have path := h.active.ready.path fragments.totalArgsOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded totalArgs s).pc = w.base + word 436 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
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

theorem Family.doTotalArgs (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 420) :
    ∃ T, a.Travel S T 4 ∧ ∀ b, w.TotalArgsStep b (S b) (T b) := by
  have next (b : Bool) := (h b).totalArgs_step z
  have l := h false
  have r := h true
  have eq := totalArgs_public (l.pcEq r) (l.spEq r.toCore)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded totalArgs (S b))
    (events := fun b => decodedEvents totalArgs (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure TwiceArgsStep (w : Session) (b : Bool) (s t : State) : Prop
    extends w.Quiet b s t 492 where
  path : w.Parent b s (decodedEvents twiceArgs s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = s.readReg64 .x24
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x19
  scalars : t.readReg64 .x27 = s.readReg64 .x27
  first : t.readReg64 .x0 = s.readReg64 .x19
  second : t.readReg64 .x1 = s.readReg64 .x19
  third : t.readReg64 .x2 = s.readReg64 .x23

theorem Here.twiceArgs_step (h : w.Here b s 476) (z : w.Shared) :
    w.TwiceArgsStep b s (runDecoded twiceArgs s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,first,second,third⟩ := twiceArgs_effect s
  have path := h.active.ready.path fragments.twiceArgsOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded twiceArgs s).pc = w.base + word 492 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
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

theorem Family.doTwiceArgs (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 476) :
    ∃ T, a.Travel S T 4 ∧ ∀ b, w.TwiceArgsStep b (S b) (T b) := by
  have next (b : Bool) := (h b).twiceArgs_step z
  have l := h false
  have r := h true
  have eq := twiceArgs_public (l.pcEq r) (l.spEq r.toCore)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded twiceArgs (S b))
    (events := fun b => decodedEvents twiceArgs (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure BucketCopyStep (w : Session) (b : Bool) (s t : State) : Prop
    extends w.Quiet b s t 284 where
  path : w.Parent b s (decodedEvents bucketCopy s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = s.readReg64 .x24
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x27
  zero : t.readReg64 .x9 = 0#64

theorem Here.bucketCopy_step (h : w.Here b s 280) (z : w.Shared) :
    w.BucketCopyStep b s (runDecoded bucketCopy s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,zero⟩ := bucketCopy_effect s
  have path := h.active.ready.path fragments.bucketCopyOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded bucketCopy s).pc = w.base + word 284 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars,
    zero⟩

theorem Family.doBucketCopy (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 280) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.BucketCopyStep b (S b) (T b) := by
  have next (b : Bool) := (h b).bucketCopy_step z
  have l := h false
  have r := h true
  have eq := bucketCopy_public (l.pcEq r) (l.spEq r.toCore)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded bucketCopy (S b))
    (events := fun b => decodedEvents bucketCopy (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

end Session
end Crypto.Kzg.G1Lincomb.ARM64
