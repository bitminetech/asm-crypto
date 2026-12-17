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

structure InitGuardStep (w : Session) (b : Bool) (s t : State) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (decodedEvents initGuard s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = s.readReg64 .x24
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x27

theorem Here.initGuard_step (h : w.Here b s 108) (z : w.Shared)
    (direct : w.base + 108#64 + (if s.readReg64 .x21 = 0#64 then 424#64 else 4#64) = w.base + word off) :
    w.InitGuardStep b s (runDecoded initGuard s) off := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := initGuard_effect s
  have path := h.active.ready.path fragments.initGuardOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded initGuard s).pc = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doInitGuard (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 108)
    (direct : ∀ b, w.base + 108#64 + (if (S b).readReg64 .x21 = 0#64 then 424#64 else 4#64) = w.base + word off) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.InitGuardStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).initGuard_step z (direct b)
  have l := h false
  have r := h true
  have eq := initGuard_public (l.pcEq r) (l.spEq r.toCore) ((next false).pcEq (next true).toHere)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded initGuard (S b))
    (events := fun b => decodedEvents initGuard (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ConvertStartStep (w : Session) (b : Bool) (s t : State) : Prop
    extends w.Quiet b s t 116 where
  path : w.Parent b s (decodedEvents convertStart s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = 0#64
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x27

theorem Here.convertStart_step (h : w.Here b s 112) (z : w.Shared) :
    w.ConvertStartStep b s (runDecoded convertStart s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := convertStart_effect s
  have path := h.active.ready.path fragments.convertStartOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded convertStart s).pc = w.base + word 116 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doConvertStart (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 112) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.ConvertStartStep b (S b) (T b) := by
  have next (b : Bool) := (h b).convertStart_step z
  have l := h false
  have r := h true
  have eq := convertStart_public (l.pcEq r) (l.spEq r.toCore)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded convertStart (S b))
    (events := fun b => decodedEvents convertStart (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ConvertNextStep (w : Session) (b : Bool) (s t : State) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (decodedEvents convertNext s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = s.readReg64 .x24 + 1#64
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x27

theorem Here.convertNext_step (h : w.Here b s 128) (z : w.Shared)
    (direct : w.base + 128#64 + (if s.readReg64 .x24 + 1#64 < s.readReg64 .x21 then (-12#64) else 12#64) = w.base + word off) :
    w.ConvertNextStep b s (runDecoded convertNext s) off := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := convertNext_effect s
  have path := h.active.ready.path fragments.convertNextOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded convertNext s).pc = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doConvertNext (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 128)
    (direct : ∀ b, w.base + 128#64 + (if (S b).readReg64 .x24 + 1#64 < (S b).readReg64 .x21 then (-12#64) else 12#64) = w.base + word off) :
    ∃ T, a.Travel S T 3 ∧ ∀ b, w.ConvertNextStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).convertNext_step z (direct b)
  have l := h false
  have r := h true
  have eq := convertNext_public (l.pcEq r) (l.spEq r.toCore) ((next false).pcEq (next true).toHere)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded convertNext (S b))
    (events := fun b => decodedEvents convertNext (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ScanStartStep (w : Session) (b : Bool) (s t : State) : Prop
    extends w.Quiet b s t 148 where
  path : w.Parent b s (decodedEvents scanStart s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = s.readReg64 .x24
  win : t.readReg64 .x25 = 32#64
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x23 + 36864#64

theorem Here.scanStart_step (h : w.Here b s 140) (z : w.Shared) :
    w.ScanStartStep b s (runDecoded scanStart s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := scanStart_effect s
  have path := h.active.ready.path fragments.scanStartOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded scanStart s).pc = w.base + word 148 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doScanStart (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 140) :
    ∃ T, a.Travel S T 2 ∧ ∀ b, w.ScanStartStep b (S b) (T b) := by
  have next (b : Bool) := (h b).scanStart_step z
  have l := h false
  have r := h true
  have eq := scanStart_public (l.pcEq r) (l.spEq r.toCore)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded scanStart (S b))
    (events := fun b => decodedEvents scanStart (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ScanWindowStep (w : Session) (b : Bool) (s t : State) : Prop
    extends w.Quiet b s t 156 where
  path : w.Parent b s (decodedEvents scanWindow s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = 0#64
  win : t.readReg64 .x25 = s.readReg64 .x25 + (-1#64)
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x27

theorem Here.scanWindow_step (h : w.Here b s 148) (z : w.Shared) :
    w.ScanWindowStep b s (runDecoded scanWindow s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := scanWindow_effect s
  have path := h.active.ready.path fragments.scanWindowOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded scanWindow s).pc = w.base + word 156 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doScanWindow (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 148) :
    ∃ T, a.Travel S T 2 ∧ ∀ b, w.ScanWindowStep b (S b) (T b) := by
  have next (b : Bool) := (h b).scanWindow_step z
  have l := h false
  have r := h true
  have eq := scanWindow_public (l.pcEq r) (l.spEq r.toCore)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded scanWindow (S b))
    (events := fun b => decodedEvents scanWindow (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ScanNextStep (w : Session) (b : Bool) (s t : State) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (decodedEvents scanNext s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = s.readReg64 .x24 + 1#64
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x27

theorem Here.scanNext_step (h : w.Here b s 168) (z : w.Shared)
    (direct : w.base + 168#64 + (if s.readReg64 .x24 + 1#64 < s.readReg64 .x21 then (-12#64) else 12#64) = w.base + word off) :
    w.ScanNextStep b s (runDecoded scanNext s) off := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := scanNext_effect s
  have path := h.active.ready.path fragments.scanNextOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded scanNext s).pc = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doScanNext (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 168)
    (direct : ∀ b, w.base + 168#64 + (if (S b).readReg64 .x24 + 1#64 < (S b).readReg64 .x21 then (-12#64) else 12#64) = w.base + word off) :
    ∃ T, a.Travel S T 3 ∧ ∀ b, w.ScanNextStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).scanNext_step z (direct b)
  have l := h false
  have r := h true
  have eq := scanNext_public (l.pcEq r) (l.spEq r.toCore) ((next false).pcEq (next true).toHere)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded scanNext (S b))
    (events := fun b => decodedEvents scanNext (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ScanMoreStep (w : Session) (b : Bool) (s t : State) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (decodedEvents scanMore s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = s.readReg64 .x24
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x27

theorem Here.scanMore_step (h : w.Here b s 180) (z : w.Shared)
    (direct : w.base + 180#64 + (if s.readReg64 .x25 ≠ 0#64 then (-32#64) else 4#64) = w.base + word off) :
    w.ScanMoreStep b s (runDecoded scanMore s) off := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := scanMore_effect s
  have path := h.active.ready.path fragments.scanMoreOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded scanMore s).pc = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doScanMore (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 180)
    (direct : ∀ b, w.base + 180#64 + (if (S b).readReg64 .x25 ≠ 0#64 then (-32#64) else 4#64) = w.base + word off) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.ScanMoreStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).scanMore_step z (direct b)
  have l := h false
  have r := h true
  have eq := scanMore_public (l.pcEq r) (l.spEq r.toCore) ((next false).pcEq (next true).toHere)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded scanMore (S b))
    (events := fun b => decodedEvents scanMore (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ScanEndStep (w : Session) (b : Bool) (s t : State) : Prop
    extends w.Quiet b s t 532 where
  path : w.Parent b s (decodedEvents scanEnd s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = s.readReg64 .x24
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x27

theorem Here.scanEnd_step (h : w.Here b s 184) (z : w.Shared) :
    w.ScanEndStep b s (runDecoded scanEnd s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := scanEnd_effect s
  have path := h.active.ready.path fragments.scanEndOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded scanEnd s).pc = w.base + word 532 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doScanEnd (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 184) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.ScanEndStep b (S b) (T b) := by
  have next (b : Bool) := (h b).scanEnd_step z
  have l := h false
  have r := h true
  have eq := scanEnd_public (l.pcEq r) (l.spEq r.toCore)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded scanEnd (S b))
    (events := fun b => decodedEvents scanEnd (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ClearNextStep (w : Session) (b : Bool) (s t : State) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (decodedEvents clearNext s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = s.readReg64 .x24 + 1#64
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x27
  literal : t.readReg64 .x11 = s.readReg64 .x11

theorem Here.clearNext_step (h : w.Here b s 228) (z : w.Shared)
    (direct : w.base + 228#64 + (if s.readReg64 .x24 + 1#64 < 258#64 then (-32#64) else 12#64) = w.base + word off) :
    w.ClearNextStep b s (runDecoded clearNext s) off := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,literal⟩ := clearNext_effect s
  have path := h.active.ready.path fragments.clearNextOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded clearNext s).pc = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars,
    literal⟩

theorem Family.doClearNext (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 228)
    (direct : ∀ b, w.base + 228#64 + (if (S b).readReg64 .x24 + 1#64 < 258#64 then (-32#64) else 12#64) = w.base + word off) :
    ∃ T, a.Travel S T 3 ∧ ∀ b, w.ClearNextStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).clearNext_step z (direct b)
  have l := h false
  have r := h true
  have eq := clearNext_public (l.pcEq r) (l.spEq r.toCore) ((next false).pcEq (next true).toHere)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded clearNext (S b))
    (events := fun b => decodedEvents clearNext (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure BucketStartStep (w : Session) (b : Bool) (s t : State) : Prop
    extends w.Quiet b s t 244 where
  path : w.Parent b s (decodedEvents bucketStart s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = 0#64
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x27

theorem Here.bucketStart_step (h : w.Here b s 240) (z : w.Shared) :
    w.BucketStartStep b s (runDecoded bucketStart s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := bucketStart_effect s
  have path := h.active.ready.path fragments.bucketStartOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded bucketStart s).pc = w.base + word 244 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doBucketStart (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 240) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.BucketStartStep b (S b) (T b) := by
  have next (b : Bool) := (h b).bucketStart_step z
  have l := h false
  have r := h true
  have eq := bucketStart_public (l.pcEq r) (l.spEq r.toCore)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded bucketStart (S b))
    (events := fun b => decodedEvents bucketStart (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure BucketNextStep (w : Session) (b : Bool) (s t : State) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (decodedEvents bucketNext s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = s.readReg64 .x24 + 1#64
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x27

theorem Here.bucketNext_step (h : w.Here b s 304) (z : w.Shared)
    (direct : w.base + 304#64 + (if s.readReg64 .x24 + 1#64 < s.readReg64 .x21 then (-60#64) else 12#64) = w.base + word off) :
    w.BucketNextStep b s (runDecoded bucketNext s) off := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := bucketNext_effect s
  have path := h.active.ready.path fragments.bucketNextOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded bucketNext s).pc = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doBucketNext (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 304)
    (direct : ∀ b, w.base + 304#64 + (if (S b).readReg64 .x24 + 1#64 < (S b).readReg64 .x21 then (-60#64) else 12#64) = w.base + word off) :
    ∃ T, a.Travel S T 3 ∧ ∀ b, w.BucketNextStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).bucketNext_step z (direct b)
  have l := h false
  have r := h true
  have eq := bucketNext_public (l.pcEq r) (l.spEq r.toCore) ((next false).pcEq (next true).toHere)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded bucketNext (S b))
    (events := fun b => decodedEvents bucketNext (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure RunningStartStep (w : Session) (b : Bool) (s t : State) : Prop
    extends w.Quiet b s t 320 where
  path : w.Parent b s (decodedEvents runningStart s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = 255#64
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x27

theorem Here.runningStart_step (h : w.Here b s 316) (z : w.Shared) :
    w.RunningStartStep b s (runDecoded runningStart s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := runningStart_effect s
  have path := h.active.ready.path fragments.runningStartOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded runningStart s).pc = w.base + word 320 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doRunningStart (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 316) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.RunningStartStep b (S b) (T b) := by
  have next (b : Bool) := (h b).runningStart_step z
  have l := h false
  have r := h true
  have eq := runningStart_public (l.pcEq r) (l.spEq r.toCore)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded runningStart (S b))
    (events := fun b => decodedEvents runningStart (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure RunningNextStep (w : Session) (b : Bool) (s t : State) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (decodedEvents runningNext s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = s.readReg64 .x24 + (-1#64)
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x27

theorem Here.runningNext_step (h : w.Here b s 412) (z : w.Shared)
    (direct : w.base + 412#64 + (if s.readReg64 .x24 + (-1#64) ≠ 0#64 then (-92#64) else 8#64) = w.base + word off) :
    w.RunningNextStep b s (runDecoded runningNext s) off := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := runningNext_effect s
  have path := h.active.ready.path fragments.runningNextOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded runningNext s).pc = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doRunningNext (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 412)
    (direct : ∀ b, w.base + 412#64 + (if (S b).readReg64 .x24 + (-1#64) ≠ 0#64 then (-92#64) else 8#64) = w.base + word off) :
    ∃ T, a.Travel S T 2 ∧ ∀ b, w.RunningNextStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).runningNext_step z (direct b)
  have l := h false
  have r := h true
  have eq := runningNext_public (l.pcEq r) (l.spEq r.toCore) ((next false).pcEq (next true).toHere)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded runningNext (S b))
    (events := fun b => decodedEvents runningNext (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure TotalGuardStep (w : Session) (b : Bool) (s t : State) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (decodedEvents totalGuard s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = s.readReg64 .x24
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x27

theorem Here.totalGuard_step (h : w.Here b s 464) (z : w.Shared)
    (direct : w.base + 464#64 + (if s.readReg64 .x25 = 0#64 then 68#64 else 4#64) = w.base + word off) :
    w.TotalGuardStep b s (runDecoded totalGuard s) off := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := totalGuard_effect s
  have path := h.active.ready.path fragments.totalGuardOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded totalGuard s).pc = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doTotalGuard (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 464)
    (direct : ∀ b, w.base + 464#64 + (if (S b).readReg64 .x25 = 0#64 then 68#64 else 4#64) = w.base + word off) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.TotalGuardStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).totalGuard_step z (direct b)
  have l := h false
  have r := h true
  have eq := totalGuard_public (l.pcEq r) (l.spEq r.toCore) ((next false).pcEq (next true).toHere)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded totalGuard (S b))
    (events := fun b => decodedEvents totalGuard (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure TwiceStartStep (w : Session) (b : Bool) (s t : State) : Prop
    extends w.Quiet b s t 476 where
  path : w.Parent b s (decodedEvents twiceStart s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = 8#64
  win : t.readReg64 .x25 = s.readReg64 .x25 + (-1#64)
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x27

theorem Here.twiceStart_step (h : w.Here b s 468) (z : w.Shared) :
    w.TwiceStartStep b s (runDecoded twiceStart s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := twiceStart_effect s
  have path := h.active.ready.path fragments.twiceStartOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded twiceStart s).pc = w.base + word 476 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doTwiceStart (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 468) :
    ∃ T, a.Travel S T 2 ∧ ∀ b, w.TwiceStartStep b (S b) (T b) := by
  have next (b : Bool) := (h b).twiceStart_step z
  have l := h false
  have r := h true
  have eq := twiceStart_public (l.pcEq r) (l.spEq r.toCore)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded twiceStart (S b))
    (events := fun b => decodedEvents twiceStart (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure TwiceNextStep (w : Session) (b : Bool) (s t : State) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (decodedEvents twiceNext s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = s.readReg64 .x24 + (-1#64)
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x27

theorem Here.twiceNext_step (h : w.Here b s 520) (z : w.Shared)
    (direct : w.base + 520#64 + (if s.readReg64 .x24 + (-1#64) ≠ 0#64 then (-44#64) else 8#64) = w.base + word off) :
    w.TwiceNextStep b s (runDecoded twiceNext s) off := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := twiceNext_effect s
  have path := h.active.ready.path fragments.twiceNextOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded twiceNext s).pc = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doTwiceNext (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 520)
    (direct : ∀ b, w.base + 520#64 + (if (S b).readReg64 .x24 + (-1#64) ≠ 0#64 then (-44#64) else 8#64) = w.base + word off) :
    ∃ T, a.Travel S T 2 ∧ ∀ b, w.TwiceNextStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).twiceNext_step z (direct b)
  have l := h false
  have r := h true
  have eq := twiceNext_public (l.pcEq r) (l.spEq r.toCore) ((next false).pcEq (next true).toHere)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded twiceNext (S b))
    (events := fun b => decodedEvents twiceNext (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure RestartStep (w : Session) (b : Bool) (s t : State) : Prop
    extends w.Quiet b s t 188 where
  path : w.Parent b s (decodedEvents restart s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = s.readReg64 .x24
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x27

theorem Here.restart_step (h : w.Here b s 528) (z : w.Shared) :
    w.RestartStep b s (runDecoded restart s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := restart_effect s
  have path := h.active.ready.path fragments.restartOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded restart s).pc = w.base + word 188 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doRestart (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 528) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.RestartStep b (S b) (T b) := by
  have next (b : Bool) := (h b).restart_step z
  have l := h false
  have r := h true
  have eq := restart_public (l.pcEq r) (l.spEq r.toCore)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded restart (S b))
    (events := fun b => decodedEvents restart (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure SuccessStep (w : Session) (b : Bool) (s t : State) : Prop
    extends w.Quiet b s t 536 where
  path : w.Parent b s (decodedEvents success s) t
  memory : t.mem = s.mem
  cursor : t.readReg64 .x24 = s.readReg64 .x24
  win : t.readReg64 .x25 = s.readReg64 .x25
  dest : t.readReg64 .x26 = s.readReg64 .x26
  scalars : t.readReg64 .x27 = s.readReg64 .x27
  first : t.readReg64 .x0 = 0#64

theorem Here.success_step (h : w.Here b s 532) (z : w.Shared) :
    w.SuccessStep b s (runDecoded success s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,first⟩ := success_effect s
  have path := h.active.ready.path fragments.successOK h.pc (live.trans h.live)
  have active := h.active.same path memory
  have location : (runDecoded success s).pc = w.base + word 536 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live.trans h.live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars,
    first⟩

theorem Family.doSuccess (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 532) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.SuccessStep b (S b) (T b) := by
  have next (b : Bool) := (h b).success_step z
  have l := h false
  have r := h true
  have eq := success_public (l.pcEq r) (l.spEq r.toCore)
  exact ⟨_,a.local_path (S := S) (T := fun b => runDecoded success (S b))
    (events := fun b => decodedEvents success (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

end Session
end Crypto.Kzg.G1Lincomb.ARM64
