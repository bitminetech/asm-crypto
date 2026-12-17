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

structure InitGuardStep (w : Session) (b : Bool) (s t : CPU) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (observations initGuard s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 25#5

theorem Here.initGuard_step (h : w.Here b s 104) (z : w.Shared)
    (direct : w.base + 104#64 + (if s.reg 19#5 = 0#64 then 400#64 else 4#64) = w.base + word off) :
    w.InitGuardStep b s (execute initGuard s) off := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := initGuard_effect s
  have path := h.active.ready.path fragments.initGuardOK h.pc (initGuard_grants)
  have active := h.active.same path memory
  have location : (execute initGuard s).pc = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doInitGuard (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 104)
    (direct : ∀ b, w.base + 104#64 + (if (S b).reg 19#5 = 0#64 then 400#64 else 4#64) = w.base + word off) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.InitGuardStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).initGuard_step z (direct b)
  have l := h false
  have r := h true
  have eq := initGuard_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute initGuard (S b))
    (events := fun b => observations initGuard (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ConvertStartStep (w : Session) (b : Bool) (s t : CPU) : Prop
    extends w.Quiet b s t 110 where
  path : w.Parent b s (observations convertStart s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = 0#64
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 25#5

theorem Here.convertStart_step (h : w.Here b s 108) (z : w.Shared) :
    w.ConvertStartStep b s (execute convertStart s) := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := convertStart_effect s
  have path := h.active.ready.path fragments.convertStartOK h.pc (convertStart_grants)
  have active := h.active.same path memory
  have location : (execute convertStart s).pc = w.base + word 110 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doConvertStart (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 108) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.ConvertStartStep b (S b) (T b) := by
  have next (b : Bool) := (h b).convertStart_step z
  have l := h false
  have r := h true
  have eq := convertStart_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute convertStart (S b))
    (events := fun b => observations convertStart (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ConvertNextStep (w : Session) (b : Bool) (s t : CPU) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (observations convertNext s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5 + 1#64
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 25#5

theorem Here.convertNext_step (h : w.Here b s 126) (z : w.Shared)
    (direct : w.base + 126#64 + (if s.reg 22#5 + 1#64 < s.reg 19#5 then (-16#64) else 6#64) = w.base + word off) :
    w.ConvertNextStep b s (execute convertNext s) off := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := convertNext_effect s
  have path := h.active.ready.path fragments.convertNextOK h.pc (convertNext_grants)
  have active := h.active.same path memory
  have location : (execute convertNext s).pc = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doConvertNext (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 126)
    (direct : ∀ b, w.base + 126#64 + (if (S b).reg 22#5 + 1#64 < (S b).reg 19#5 then (-16#64) else 6#64) = w.base + word off) :
    ∃ T, a.Travel S T 2 ∧ ∀ b, w.ConvertNextStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).convertNext_step z (direct b)
  have l := h false
  have r := h true
  have eq := convertNext_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute convertNext (S b))
    (events := fun b => observations convertNext (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ScanStartStep (w : Session) (b : Bool) (s t : CPU) : Prop
    extends w.Quiet b s t 140 where
  path : w.Parent b s (observations scanStart s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5
  win : t.reg 23#5 = 32#64
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 21#5 + 36864#64

theorem Here.scanStart_step (h : w.Here b s 132) (z : w.Shared) :
    w.ScanStartStep b s (execute scanStart s) := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := scanStart_effect s
  have path := h.active.ready.path fragments.scanStartOK h.pc (scanStart_grants)
  have active := h.active.same path memory
  have location : (execute scanStart s).pc = w.base + word 140 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doScanStart (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 132) :
    ∃ T, a.Travel S T 3 ∧ ∀ b, w.ScanStartStep b (S b) (T b) := by
  have next (b : Bool) := (h b).scanStart_step z
  have l := h false
  have r := h true
  have eq := scanStart_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute scanStart (S b))
    (events := fun b => observations scanStart (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ScanWindowStep (w : Session) (b : Bool) (s t : CPU) : Prop
    extends w.Quiet b s t 144 where
  path : w.Parent b s (observations scanWindow s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = 0#64
  win : t.reg 23#5 = s.reg 23#5 + (-1#64)
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 25#5

theorem Here.scanWindow_step (h : w.Here b s 140) (z : w.Shared) :
    w.ScanWindowStep b s (execute scanWindow s) := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := scanWindow_effect s
  have path := h.active.ready.path fragments.scanWindowOK h.pc (scanWindow_grants)
  have active := h.active.same path memory
  have location : (execute scanWindow s).pc = w.base + word 144 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doScanWindow (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 140) :
    ∃ T, a.Travel S T 2 ∧ ∀ b, w.ScanWindowStep b (S b) (T b) := by
  have next (b : Bool) := (h b).scanWindow_step z
  have l := h false
  have r := h true
  have eq := scanWindow_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute scanWindow (S b))
    (events := fun b => observations scanWindow (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ScanNextStep (w : Session) (b : Bool) (s t : CPU) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (observations scanNext s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5 + 1#64
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 25#5

theorem Here.scanNext_step (h : w.Here b s 160) (z : w.Shared)
    (direct : w.base + 160#64 + (if s.reg 22#5 + 1#64 < s.reg 19#5 then (-16#64) else 6#64) = w.base + word off) :
    w.ScanNextStep b s (execute scanNext s) off := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := scanNext_effect s
  have path := h.active.ready.path fragments.scanNextOK h.pc (scanNext_grants)
  have active := h.active.same path memory
  have location : (execute scanNext s).pc = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doScanNext (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 160)
    (direct : ∀ b, w.base + 160#64 + (if (S b).reg 22#5 + 1#64 < (S b).reg 19#5 then (-16#64) else 6#64) = w.base + word off) :
    ∃ T, a.Travel S T 2 ∧ ∀ b, w.ScanNextStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).scanNext_step z (direct b)
  have l := h false
  have r := h true
  have eq := scanNext_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute scanNext (S b))
    (events := fun b => observations scanNext (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ScanMoreStep (w : Session) (b : Bool) (s t : CPU) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (observations scanMore s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 25#5

theorem Here.scanMore_step (h : w.Here b s 166) (z : w.Shared)
    (direct : w.base + 166#64 + (if s.reg 23#5 ≠ 0#64 then (-26#64) else 4#64) = w.base + word off) :
    w.ScanMoreStep b s (execute scanMore s) off := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := scanMore_effect s
  have path := h.active.ready.path fragments.scanMoreOK h.pc (scanMore_grants)
  have active := h.active.same path memory
  have location : (execute scanMore s).pc = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doScanMore (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 166)
    (direct : ∀ b, w.base + 166#64 + (if (S b).reg 23#5 ≠ 0#64 then (-26#64) else 4#64) = w.base + word off) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.ScanMoreStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).scanMore_step z (direct b)
  have l := h false
  have r := h true
  have eq := scanMore_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute scanMore (S b))
    (events := fun b => observations scanMore (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ScanEndStep (w : Session) (b : Bool) (s t : CPU) : Prop
    extends w.Quiet b s t 504 where
  path : w.Parent b s (observations scanEnd s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 25#5

theorem Here.scanEnd_step (h : w.Here b s 170) (z : w.Shared) :
    w.ScanEndStep b s (execute scanEnd s) := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := scanEnd_effect s
  have path := h.active.ready.path fragments.scanEndOK h.pc (scanEnd_grants)
  have active := h.active.same path memory
  have location : (execute scanEnd s).pc = w.base + word 504 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doScanEnd (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 170) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.ScanEndStep b (S b) (T b) := by
  have next (b : Bool) := (h b).scanEnd_step z
  have l := h false
  have r := h true
  have eq := scanEnd_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute scanEnd (S b))
    (events := fun b => observations scanEnd (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ClearNextStep (w : Session) (b : Bool) (s t : CPU) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (observations clearNext s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5 + 1#64
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 25#5
  literal : t.reg 28#5 = s.reg 28#5

theorem Here.clearNext_step (h : w.Here b s 220) (z : w.Shared)
    (direct : w.base + 220#64 + (if s.reg 22#5 + 1#64 < 258#64 then (-38#64) else 10#64) = w.base + word off) :
    w.ClearNextStep b s (execute clearNext s) off := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,literal⟩ := clearNext_effect s
  have path := h.active.ready.path fragments.clearNextOK h.pc (clearNext_grants)
  have active := h.active.same path memory
  have location : (execute clearNext s).pc = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars,
    literal⟩

theorem Family.doClearNext (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 220)
    (direct : ∀ b, w.base + 220#64 + (if (S b).reg 22#5 + 1#64 < 258#64 then (-38#64) else 10#64) = w.base + word off) :
    ∃ T, a.Travel S T 3 ∧ ∀ b, w.ClearNextStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).clearNext_step z (direct b)
  have l := h false
  have r := h true
  have eq := clearNext_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute clearNext (S b))
    (events := fun b => observations clearNext (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure BucketStartStep (w : Session) (b : Bool) (s t : CPU) : Prop
    extends w.Quiet b s t 232 where
  path : w.Parent b s (observations bucketStart s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = 0#64
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 25#5

theorem Here.bucketStart_step (h : w.Here b s 230) (z : w.Shared) :
    w.BucketStartStep b s (execute bucketStart s) := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := bucketStart_effect s
  have path := h.active.ready.path fragments.bucketStartOK h.pc (bucketStart_grants)
  have active := h.active.same path memory
  have location : (execute bucketStart s).pc = w.base + word 232 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doBucketStart (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 230) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.BucketStartStep b (S b) (T b) := by
  have next (b : Bool) := (h b).bucketStart_step z
  have l := h false
  have r := h true
  have eq := bucketStart_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute bucketStart (S b))
    (events := fun b => observations bucketStart (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure BucketNextStep (w : Session) (b : Bool) (s t : CPU) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (observations bucketNext s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5 + 1#64
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 25#5

theorem Here.bucketNext_step (h : w.Here b s 300) (z : w.Shared)
    (direct : w.base + 300#64 + (if s.reg 22#5 + 1#64 < s.reg 19#5 then (-68#64) else 6#64) = w.base + word off) :
    w.BucketNextStep b s (execute bucketNext s) off := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := bucketNext_effect s
  have path := h.active.ready.path fragments.bucketNextOK h.pc (bucketNext_grants)
  have active := h.active.same path memory
  have location : (execute bucketNext s).pc = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doBucketNext (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 300)
    (direct : ∀ b, w.base + 300#64 + (if (S b).reg 22#5 + 1#64 < (S b).reg 19#5 then (-68#64) else 6#64) = w.base + word off) :
    ∃ T, a.Travel S T 2 ∧ ∀ b, w.BucketNextStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).bucketNext_step z (direct b)
  have l := h false
  have r := h true
  have eq := bucketNext_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute bucketNext (S b))
    (events := fun b => observations bucketNext (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure RunningStartStep (w : Session) (b : Bool) (s t : CPU) : Prop
    extends w.Quiet b s t 310 where
  path : w.Parent b s (observations runningStart s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = 255#64
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 25#5

theorem Here.runningStart_step (h : w.Here b s 306) (z : w.Shared) :
    w.RunningStartStep b s (execute runningStart s) := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := runningStart_effect s
  have path := h.active.ready.path fragments.runningStartOK h.pc (runningStart_grants)
  have active := h.active.same path memory
  have location : (execute runningStart s).pc = w.base + word 310 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doRunningStart (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 306) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.RunningStartStep b (S b) (T b) := by
  have next (b : Bool) := (h b).runningStart_step z
  have l := h false
  have r := h true
  have eq := runningStart_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute runningStart (S b))
    (events := fun b => observations runningStart (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure RunningNextStep (w : Session) (b : Bool) (s t : CPU) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (observations runningNext s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5 + (-1#64)
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 25#5

theorem Here.runningNext_step (h : w.Here b s 400) (z : w.Shared)
    (direct : w.base + 400#64 + (if s.reg 22#5 + (-1#64) ≠ 0#64 then (-90#64) else 6#64) = w.base + word off) :
    w.RunningNextStep b s (execute runningNext s) off := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := runningNext_effect s
  have path := h.active.ready.path fragments.runningNextOK h.pc (runningNext_grants)
  have active := h.active.same path memory
  have location : (execute runningNext s).pc = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doRunningNext (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 400)
    (direct : ∀ b, w.base + 400#64 + (if (S b).reg 22#5 + (-1#64) ≠ 0#64 then (-90#64) else 6#64) = w.base + word off) :
    ∃ T, a.Travel S T 2 ∧ ∀ b, w.RunningNextStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).runningNext_step z (direct b)
  have l := h false
  have r := h true
  have eq := runningNext_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute runningNext (S b))
    (events := fun b => observations runningNext (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure TotalGuardStep (w : Session) (b : Bool) (s t : CPU) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (observations totalGuard s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 25#5

theorem Here.totalGuard_step (h : w.Here b s 448) (z : w.Shared)
    (direct : w.base + 448#64 + (if s.reg 23#5 = 0#64 then 56#64 else 4#64) = w.base + word off) :
    w.TotalGuardStep b s (execute totalGuard s) off := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := totalGuard_effect s
  have path := h.active.ready.path fragments.totalGuardOK h.pc (totalGuard_grants)
  have active := h.active.same path memory
  have location : (execute totalGuard s).pc = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doTotalGuard (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 448)
    (direct : ∀ b, w.base + 448#64 + (if (S b).reg 23#5 = 0#64 then 56#64 else 4#64) = w.base + word off) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.TotalGuardStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).totalGuard_step z (direct b)
  have l := h false
  have r := h true
  have eq := totalGuard_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute totalGuard (S b))
    (events := fun b => observations totalGuard (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure TwiceStartStep (w : Session) (b : Bool) (s t : CPU) : Prop
    extends w.Quiet b s t 456 where
  path : w.Parent b s (observations twiceStart s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = 8#64
  win : t.reg 23#5 = s.reg 23#5 + (-1#64)
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 25#5

theorem Here.twiceStart_step (h : w.Here b s 452) (z : w.Shared) :
    w.TwiceStartStep b s (execute twiceStart s) := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := twiceStart_effect s
  have path := h.active.ready.path fragments.twiceStartOK h.pc (twiceStart_grants)
  have active := h.active.same path memory
  have location : (execute twiceStart s).pc = w.base + word 456 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doTwiceStart (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 452) :
    ∃ T, a.Travel S T 2 ∧ ∀ b, w.TwiceStartStep b (S b) (T b) := by
  have next (b : Bool) := (h b).twiceStart_step z
  have l := h false
  have r := h true
  have eq := twiceStart_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute twiceStart (S b))
    (events := fun b => observations twiceStart (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure TwiceNextStep (w : Session) (b : Bool) (s t : CPU) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (observations twiceNext s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5 + (-1#64)
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 25#5

theorem Here.twiceNext_step (h : w.Here b s 496) (z : w.Shared)
    (direct : w.base + 496#64 + (if s.reg 22#5 + (-1#64) ≠ 0#64 then (-40#64) else 6#64) = w.base + word off) :
    w.TwiceNextStep b s (execute twiceNext s) off := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := twiceNext_effect s
  have path := h.active.ready.path fragments.twiceNextOK h.pc (twiceNext_grants)
  have active := h.active.same path memory
  have location : (execute twiceNext s).pc = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doTwiceNext (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 496)
    (direct : ∀ b, w.base + 496#64 + (if (S b).reg 22#5 + (-1#64) ≠ 0#64 then (-40#64) else 6#64) = w.base + word off) :
    ∃ T, a.Travel S T 2 ∧ ∀ b, w.TwiceNextStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).twiceNext_step z (direct b)
  have l := h false
  have r := h true
  have eq := twiceNext_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute twiceNext (S b))
    (events := fun b => observations twiceNext (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure RestartStep (w : Session) (b : Bool) (s t : CPU) : Prop
    extends w.Quiet b s t 172 where
  path : w.Parent b s (observations restart s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 25#5

theorem Here.restart_step (h : w.Here b s 502) (z : w.Shared) :
    w.RestartStep b s (execute restart s) := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars⟩ := restart_effect s
  have path := h.active.ready.path fragments.restartOK h.pc (restart_grants)
  have active := h.active.same path memory
  have location : (execute restart s).pc = w.base + word 172 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars⟩

theorem Family.doRestart (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 502) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.RestartStep b (S b) (T b) := by
  have next (b : Bool) := (h b).restart_step z
  have l := h false
  have r := h true
  have eq := restart_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute restart (S b))
    (events := fun b => observations restart (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure SuccessStep (w : Session) (b : Bool) (s t : CPU) : Prop
    extends w.Quiet b s t 506 where
  path : w.Parent b s (observations success s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 25#5
  first : t.reg 10#5 = 0#64

theorem Here.success_step (h : w.Here b s 504) (z : w.Shared) :
    w.SuccessStep b s (execute success s) := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,first⟩ := success_effect s
  have path := h.active.ready.path fragments.successOK h.pc (success_grants)
  have active := h.active.same path memory
  have location : (execute success s).pc = w.base + word 506 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars,
    first⟩

theorem Family.doSuccess (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 504) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.SuccessStep b (S b) (T b) := by
  have next (b : Bool) := (h b).success_step z
  have l := h false
  have r := h true
  have eq := success_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute success (S b))
    (events := fun b => observations success (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

end Session
end Crypto.Kzg.G1Lincomb.RISCV64
