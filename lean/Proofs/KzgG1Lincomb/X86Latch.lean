import Proofs.KzgG1Lincomb.Buffers
import Proofs.KzgG1Lincomb.X86Advance

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {s t : Cpu} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


open Crypto.Kzg.G1Fft (wordAt Copied HasPoint same_point)
open Crypto.Kzg.BatchInverse (Outside slot)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open EthLib.Cryptography.Bls (G1)

namespace Session
variable {w : Session} {b b' : Bool} {i l off k : Nat} {S T U : States} {a : Family w}

structure InitGuardStep (w : Session) (b : Bool) (s t : Cpu) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (parentTrace initGuard s) t
  memory : t.mem = s.mem
  cursor : t.regs.get .r15 = s.regs.get .r15
  sameWin : window t = window s
  sameBase : factorBase t = factorBase s

theorem Here.initGuard_step (h : w.Here b s 98) (z : w.Shared)
    (direct : w.base + 98#64 + (if s.regs.get .r12 = 0#64 then 527#64 else 9#64) = w.base + word off) :
    w.InitGuardStep b s (execute initGuard s) off := by
  have can : canonical (s.rip + 527#64) = true := by
    rw [h.pc,BitVec.add_assoc]
    exact h.active.ready.canonicalAt (i := 625) (by decide)
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor⟩ := initGuard_effect s h.live can
  have path := h.active.ready.path (fragments w.adx).initGuardOK h.pc (initGuard_grants) live
  have active := h.active.same path memory
  have location : (execute initGuard s).rip = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    by rw [window,window,stack,memory],
    by rw [factorBase,factorBase,stack,memory]⟩

theorem Family.doInitGuard (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 98)
    (direct : ∀ b, w.base + 98#64 + (if (S b).regs.get .r12 = 0#64 then 527#64 else 9#64) = w.base + word off) :
    ∃ T, a.Travel S T 2 ∧ ∀ b, w.InitGuardStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).initGuard_step z (direct b)
  have l := h false
  have r := h true
  have eq := initGuard_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute initGuard (S b))
    (events := fun b => parentTrace initGuard (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ConvertStartStep (w : Session) (b : Bool) (s t : Cpu) : Prop
    extends w.Quiet b s t 110 where
  path : w.Parent b s (parentTrace convertStart s) t
  memory : t.mem = s.mem
  cursor : t.regs.get .r15 = 0#64
  sameWin : window t = window s
  sameBase : factorBase t = factorBase s

theorem Here.convertStart_step (h : w.Here b s 107) (z : w.Shared) :
    w.ConvertStartStep b s (execute convertStart s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor⟩ := convertStart_effect s h.live
  have path := h.active.ready.path (fragments w.adx).convertStartOK h.pc (convertStart_grants) live
  have active := h.active.same path memory
  have location : (execute convertStart s).rip = w.base + word 110 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    by rw [window,window,stack,memory],
    by rw [factorBase,factorBase,stack,memory]⟩

theorem Family.doConvertStart (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 107) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.ConvertStartStep b (S b) (T b) := by
  have next (b : Bool) := (h b).convertStart_step z
  have l := h false
  have r := h true
  have eq := convertStart_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute convertStart (S b))
    (events := fun b => parentTrace convertStart (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ConvertNextStep (w : Session) (b : Bool) (s t : Cpu) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (parentTrace convertNext s) t
  memory : t.mem = s.mem
  cursor : t.regs.get .r15 = s.regs.get .r15 + 1#64
  sameWin : window t = window s
  sameBase : factorBase t = factorBase s

theorem Here.convertNext_step (h : w.Here b s 134) (z : w.Shared)
    (direct : w.base + 134#64 + (if s.regs.get .r15 + 1#64 < s.regs.get .r12 then (-24#64) else 9#64) = w.base + word off) :
    w.ConvertNextStep b s (execute convertNext s) off := by
  have can : canonical (s.rip + (-24#64)) = true := by
    rw [h.pc,BitVec.add_assoc]
    exact h.active.ready.canonicalAt (i := 110) (by decide)
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor⟩ := convertNext_effect s h.live can
  have path := h.active.ready.path (fragments w.adx).convertNextOK h.pc (convertNext_grants) live
  have active := h.active.same path memory
  have location : (execute convertNext s).rip = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    by rw [window,window,stack,memory],
    by rw [factorBase,factorBase,stack,memory]⟩

theorem Family.doConvertNext (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 134)
    (direct : ∀ b, w.base + 134#64 + (if (S b).regs.get .r15 + 1#64 < (S b).regs.get .r12 then (-24#64) else 9#64) = w.base + word off) :
    ∃ T, a.Travel S T 3 ∧ ∀ b, w.ConvertNextStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).convertNext_step z (direct b)
  have l := h false
  have r := h true
  have eq := convertNext_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute convertNext (S b))
    (events := fun b => parentTrace convertNext (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ScanStartStep (w : Session) (b : Bool) (s t : Cpu) : Prop
    extends w.Quiet b s t 149 where
  path : w.Parent b s (parentTrace scanStart s) t
  memory : t.mem = s.mem
  cursor : t.regs.get .r15 = s.regs.get .r15
  win : t.regs.get .r8 = 32#64
  sameWin : window t = window s

theorem Here.scanStart_step (h : w.Here b s 143) (z : w.Shared) :
    w.ScanStartStep b s (execute scanStart s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win⟩ := scanStart_effect s h.live
  have path := h.active.ready.path (fragments w.adx).scanStartOK h.pc (scanStart_grants) live
  have active := h.active.same path memory
  have location : (execute scanStart s).rip = w.base + word 149 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    by rw [window,window,stack,memory]⟩

theorem Family.doScanStart (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 143) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.ScanStartStep b (S b) (T b) := by
  have next (b : Bool) := (h b).scanStart_step z
  have l := h false
  have r := h true
  have eq := scanStart_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute scanStart (S b))
    (events := fun b => parentTrace scanStart (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ScanWindowStep (w : Session) (b : Bool) (s t : Cpu) : Prop
    extends w.Quiet b s t 156 where
  path : w.Parent b s (parentTrace scanWindow s) t
  memory : t.mem = s.mem
  cursor : t.regs.get .r15 = 0#64
  win : t.regs.get .r8 = s.regs.get .r8 - 1#64
  sameWin : window t = window s

theorem Here.scanWindow_step (h : w.Here b s 149) (z : w.Shared) :
    w.ScanWindowStep b s (execute scanWindow s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win⟩ := scanWindow_effect s h.live
  have path := h.active.ready.path (fragments w.adx).scanWindowOK h.pc (scanWindow_grants) live
  have active := h.active.same path memory
  have location : (execute scanWindow s).rip = w.base + word 156 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    by rw [window,window,stack,memory]⟩

theorem Family.doScanWindow (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 149) :
    ∃ T, a.Travel S T 2 ∧ ∀ b, w.ScanWindowStep b (S b) (T b) := by
  have next (b : Bool) := (h b).scanWindow_step z
  have l := h false
  have r := h true
  have eq := scanWindow_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute scanWindow (S b))
    (events := fun b => parentTrace scanWindow (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ScanNextStep (w : Session) (b : Bool) (s t : Cpu) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (parentTrace scanNext s) t
  memory : t.mem = s.mem
  cursor : t.regs.get .r15 = s.regs.get .r15 + 1#64
  win : t.regs.get .r8 = s.regs.get .r8
  sameWin : window t = window s

theorem Here.scanNext_step (h : w.Here b s 176) (z : w.Shared)
    (direct : w.base + 176#64 + (if s.regs.get .r15 + 1#64 < s.regs.get .r12 then (-20#64) else 9#64) = w.base + word off) :
    w.ScanNextStep b s (execute scanNext s) off := by
  have can : canonical (s.rip + (-20#64)) = true := by
    rw [h.pc,BitVec.add_assoc]
    exact h.active.ready.canonicalAt (i := 156) (by decide)
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win⟩ := scanNext_effect s h.live can
  have path := h.active.ready.path (fragments w.adx).scanNextOK h.pc (scanNext_grants) live
  have active := h.active.same path memory
  have location : (execute scanNext s).rip = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    by rw [window,window,stack,memory]⟩

theorem Family.doScanNext (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 176)
    (direct : ∀ b, w.base + 176#64 + (if (S b).regs.get .r15 + 1#64 < (S b).regs.get .r12 then (-20#64) else 9#64) = w.base + word off) :
    ∃ T, a.Travel S T 3 ∧ ∀ b, w.ScanNextStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).scanNext_step z (direct b)
  have l := h false
  have r := h true
  have eq := scanNext_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute scanNext (S b))
    (events := fun b => parentTrace scanNext (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ScanMoreStep (w : Session) (b : Bool) (s t : Cpu) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (parentTrace scanMore s) t
  memory : t.mem = s.mem
  cursor : t.regs.get .r15 = s.regs.get .r15
  win : t.regs.get .r8 = s.regs.get .r8
  sameWin : window t = window s

theorem Here.scanMore_step (h : w.Here b s 185) (z : w.Shared)
    (direct : w.base + 185#64 + (if s.regs.get .r8 ≠ 0#64 then (-36#64) else 5#64) = w.base + word off) :
    w.ScanMoreStep b s (execute scanMore s) off := by
  have can : canonical (s.rip + (-36#64)) = true := by
    rw [h.pc,BitVec.add_assoc]
    exact h.active.ready.canonicalAt (i := 149) (by decide)
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win⟩ := scanMore_effect s h.live can
  have path := h.active.ready.path (fragments w.adx).scanMoreOK h.pc (scanMore_grants) live
  have active := h.active.same path memory
  have location : (execute scanMore s).rip = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    by rw [window,window,stack,memory]⟩

theorem Family.doScanMore (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 185)
    (direct : ∀ b, w.base + 185#64 + (if (S b).regs.get .r8 ≠ 0#64 then (-36#64) else 5#64) = w.base + word off) :
    ∃ T, a.Travel S T 2 ∧ ∀ b, w.ScanMoreStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).scanMore_step z (direct b)
  have l := h false
  have r := h true
  have eq := scanMore_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute scanMore (S b))
    (events := fun b => parentTrace scanMore (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ScanEndStep (w : Session) (b : Bool) (s t : Cpu) : Prop
    extends w.Quiet b s t 625 where
  path : w.Parent b s (parentTrace scanEnd s) t
  memory : t.mem = s.mem
  cursor : t.regs.get .r15 = s.regs.get .r15
  sameWin : window t = window s

theorem Here.scanEnd_step (h : w.Here b s 190) (z : w.Shared) :
    w.ScanEndStep b s (execute scanEnd s) := by
  have can : canonical (s.rip + 435#64) = true := by
    rw [h.pc,BitVec.add_assoc]
    exact h.active.ready.canonicalAt (i := 625) (by decide)
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor⟩ := scanEnd_effect s h.live can
  have path := h.active.ready.path (fragments w.adx).scanEndOK h.pc (scanEnd_grants) live
  have active := h.active.same path memory
  have location : (execute scanEnd s).rip = w.base + word 625 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    by rw [window,window,stack,memory]⟩

theorem Family.doScanEnd (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 190) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.ScanEndStep b (S b) (T b) := by
  have next (b : Bool) := (h b).scanEnd_step z
  have l := h false
  have r := h true
  have eq := scanEnd_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute scanEnd (S b))
    (events := fun b => parentTrace scanEnd (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ClearNextStep (w : Session) (b : Bool) (s t : Cpu) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (parentTrace clearNext s) t
  memory : t.mem = s.mem
  cursor : t.regs.get .r15 = s.regs.get .r15 + 1#64
  literal : t.regs.get .r11 = s.regs.get .r11
  sameWin : window t = window s

theorem Here.clearNext_step (h : w.Here b s 249) (z : w.Shared)
    (direct : w.base + 249#64 + (if s.regs.get .r15 + 1#64 < 258#64 then (-36#64) else 13#64) = w.base + word off) :
    w.ClearNextStep b s (execute clearNext s) off := by
  have can : canonical (s.rip + (-36#64)) = true := by
    rw [h.pc,BitVec.add_assoc]
    exact h.active.ready.canonicalAt (i := 213) (by decide)
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,literal⟩ := clearNext_effect s h.live can
  have path := h.active.ready.path (fragments w.adx).clearNextOK h.pc (clearNext_grants) live
  have active := h.active.same path memory
  have location : (execute clearNext s).rip = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    literal,
    by rw [window,window,stack,memory]⟩

theorem Family.doClearNext (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 249)
    (direct : ∀ b, w.base + 249#64 + (if (S b).regs.get .r15 + 1#64 < 258#64 then (-36#64) else 13#64) = w.base + word off) :
    ∃ T, a.Travel S T 3 ∧ ∀ b, w.ClearNextStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).clearNext_step z (direct b)
  have l := h false
  have r := h true
  have eq := clearNext_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute clearNext (S b))
    (events := fun b => parentTrace clearNext (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure BucketStartStep (w : Session) (b : Bool) (s t : Cpu) : Prop
    extends w.Quiet b s t 265 where
  path : w.Parent b s (parentTrace bucketStart s) t
  memory : t.mem = s.mem
  cursor : t.regs.get .r15 = 0#64
  sameWin : window t = window s

theorem Here.bucketStart_step (h : w.Here b s 262) (z : w.Shared) :
    w.BucketStartStep b s (execute bucketStart s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor⟩ := bucketStart_effect s h.live
  have path := h.active.ready.path (fragments w.adx).bucketStartOK h.pc (bucketStart_grants) live
  have active := h.active.same path memory
  have location : (execute bucketStart s).rip = w.base + word 265 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    by rw [window,window,stack,memory]⟩

theorem Family.doBucketStart (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 262) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.BucketStartStep b (S b) (T b) := by
  have next (b : Bool) := (h b).bucketStart_step z
  have l := h false
  have r := h true
  have eq := bucketStart_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute bucketStart (S b))
    (events := fun b => parentTrace bucketStart (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure BucketNextStep (w : Session) (b : Bool) (s t : Cpu) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (parentTrace bucketNext s) t
  memory : t.mem = s.mem
  cursor : t.regs.get .r15 = s.regs.get .r15 + 1#64
  sameWin : window t = window s

theorem Here.bucketNext_step (h : w.Here b s 351) (z : w.Shared)
    (direct : w.base + 351#64 + (if s.regs.get .r15 + 1#64 < s.regs.get .r12 then (-86#64) else 9#64) = w.base + word off) :
    w.BucketNextStep b s (execute bucketNext s) off := by
  have can : canonical (s.rip + (-86#64)) = true := by
    rw [h.pc,BitVec.add_assoc]
    exact h.active.ready.canonicalAt (i := 265) (by decide)
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor⟩ := bucketNext_effect s h.live can
  have path := h.active.ready.path (fragments w.adx).bucketNextOK h.pc (bucketNext_grants) live
  have active := h.active.same path memory
  have location : (execute bucketNext s).rip = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    by rw [window,window,stack,memory]⟩

theorem Family.doBucketNext (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 351)
    (direct : ∀ b, w.base + 351#64 + (if (S b).regs.get .r15 + 1#64 < (S b).regs.get .r12 then (-86#64) else 9#64) = w.base + word off) :
    ∃ T, a.Travel S T 3 ∧ ∀ b, w.BucketNextStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).bucketNext_step z (direct b)
  have l := h false
  have r := h true
  have eq := bucketNext_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute bucketNext (S b))
    (events := fun b => parentTrace bucketNext (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure RunningStartStep (w : Session) (b : Bool) (s t : Cpu) : Prop
    extends w.Quiet b s t 366 where
  path : w.Parent b s (parentTrace runningStart s) t
  memory : t.mem = s.mem
  cursor : t.regs.get .r15 = 255#64
  sameWin : window t = window s

theorem Here.runningStart_step (h : w.Here b s 360) (z : w.Shared) :
    w.RunningStartStep b s (execute runningStart s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor⟩ := runningStart_effect s h.live
  have path := h.active.ready.path (fragments w.adx).runningStartOK h.pc (runningStart_grants) live
  have active := h.active.same path memory
  have location : (execute runningStart s).rip = w.base + word 366 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    by rw [window,window,stack,memory]⟩

theorem Family.doRunningStart (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 360) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.RunningStartStep b (S b) (T b) := by
  have next (b : Bool) := (h b).runningStart_step z
  have l := h false
  have r := h true
  have eq := runningStart_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute runningStart (S b))
    (events := fun b => parentTrace runningStart (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure RunningNextStep (w : Session) (b : Bool) (s t : Cpu) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (parentTrace runningNext s) t
  memory : t.mem = s.mem
  cursor : t.regs.get .r15 = s.regs.get .r15 + (-1#64)
  sameWin : window t = window s

theorem Here.runningNext_step (h : w.Here b s 483) (z : w.Shared)
    (direct : w.base + 483#64 + (if s.regs.get .r15 + (-1#64) ≠ 0#64 then (-117#64) else 6#64) = w.base + word off) :
    w.RunningNextStep b s (execute runningNext s) off := by
  have can : canonical (s.rip + (-117#64)) = true := by
    rw [h.pc,BitVec.add_assoc]
    exact h.active.ready.canonicalAt (i := 366) (by decide)
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor⟩ := runningNext_effect s h.live can
  have path := h.active.ready.path (fragments w.adx).runningNextOK h.pc (runningNext_grants) live
  have active := h.active.same path memory
  have location : (execute runningNext s).rip = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    by rw [window,window,stack,memory]⟩

theorem Family.doRunningNext (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 483)
    (direct : ∀ b, w.base + 483#64 + (if (S b).regs.get .r15 + (-1#64) ≠ 0#64 then (-117#64) else 6#64) = w.base + word off) :
    ∃ T, a.Travel S T 2 ∧ ∀ b, w.RunningNextStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).runningNext_step z (direct b)
  have l := h false
  have r := h true
  have eq := runningNext_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute runningNext (S b))
    (events := fun b => parentTrace runningNext (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure TotalGuardStep (w : Session) (b : Bool) (s t : Cpu) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (parentTrace totalGuard s) t
  memory : t.mem = s.mem
  cursor : t.regs.get .r15 = s.regs.get .r15
  sameWin : window t = window s

theorem Here.totalGuard_step (h : w.Here b s 541) (z : w.Shared)
    (direct : w.base + 541#64 + (if s.mem.readSize .q (s.regs.get .rsp + 8#64) = 0#64 then 84#64 else 10#64) = w.base + word off) :
    w.TotalGuardStep b s (execute totalGuard s) off := by
  have can : canonical (s.rip + 84#64) = true := by
    rw [h.pc,BitVec.add_assoc]
    exact h.active.ready.canonicalAt (i := 625) (by decide)
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor⟩ := totalGuard_effect s h.live can
  have perm := (h.toCore.grants z (i := 8) (by decide)).1
  have path := h.active.ready.path (fragments w.adx).totalGuardOK h.pc (totalGuard_grants h.live perm) live
  have active := h.active.same path memory
  have location : (execute totalGuard s).rip = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    by rw [window,window,stack,memory]⟩

theorem Family.doTotalGuard (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 541)
    (direct : ∀ b, w.base + 541#64 + (if (S b).mem.readSize .q ((S b).regs.get .rsp + 8#64) = 0#64 then 84#64 else 10#64) = w.base + word off) :
    ∃ T, a.Travel S T 3 ∧ ∀ b, w.TotalGuardStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).totalGuard_step z (direct b)
  have l := h false
  have r := h true
  have eq := totalGuard_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute totalGuard (S b))
    (events := fun b => parentTrace totalGuard (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure TwiceStartStep (w : Session) (b : Bool) (s t : Cpu) : Prop
    extends w.Quiet b s t 557 where
  path : w.Parent b s (parentTrace twiceStart s) t
  memory : t.mem = s.mem
  cursor : t.regs.get .r15 = 8#64
  sameWin : window t = window s

theorem Here.twiceStart_step (h : w.Here b s 551) (z : w.Shared) :
    w.TwiceStartStep b s (execute twiceStart s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor⟩ := twiceStart_effect s h.live
  have path := h.active.ready.path (fragments w.adx).twiceStartOK h.pc (twiceStart_grants) live
  have active := h.active.same path memory
  have location : (execute twiceStart s).rip = w.base + word 557 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    by rw [window,window,stack,memory]⟩

theorem Family.doTwiceStart (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 551) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.TwiceStartStep b (S b) (T b) := by
  have next (b : Bool) := (h b).twiceStart_step z
  have l := h false
  have r := h true
  have eq := twiceStart_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute twiceStart (S b))
    (events := fun b => parentTrace twiceStart (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure TwiceNextStep (w : Session) (b : Bool) (s t : Cpu) (off : Nat) : Prop
    extends w.Quiet b s t off where
  path : w.Parent b s (parentTrace twiceNext s) t
  memory : t.mem = s.mem
  cursor : t.regs.get .r15 = s.regs.get .r15 + (-1#64)
  sameWin : window t = window s

theorem Here.twiceNext_step (h : w.Here b s 605) (z : w.Shared)
    (direct : w.base + 605#64 + (if s.regs.get .r15 + (-1#64) ≠ 0#64 then (-48#64) else 6#64) = w.base + word off) :
    w.TwiceNextStep b s (execute twiceNext s) off := by
  have can : canonical (s.rip + (-48#64)) = true := by
    rw [h.pc,BitVec.add_assoc]
    exact h.active.ready.canonicalAt (i := 557) (by decide)
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor⟩ := twiceNext_effect s h.live can
  have path := h.active.ready.path (fragments w.adx).twiceNextOK h.pc (twiceNext_grants) live
  have active := h.active.same path memory
  have location : (execute twiceNext s).rip = w.base + word off := by
    rw [pos,h.pc];exact direct
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    by rw [window,window,stack,memory]⟩

theorem Family.doTwiceNext (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 605)
    (direct : ∀ b, w.base + 605#64 + (if (S b).regs.get .r15 + (-1#64) ≠ 0#64 then (-48#64) else 6#64) = w.base + word off) :
    ∃ T, a.Travel S T 2 ∧ ∀ b, w.TwiceNextStep b (S b) (T b) off := by
  have next (b : Bool) := (h b).twiceNext_step z (direct b)
  have l := h false
  have r := h true
  have eq := twiceNext_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute twiceNext (S b))
    (events := fun b => parentTrace twiceNext (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure RestartStep (w : Session) (b : Bool) (s t : Cpu) : Prop
    extends w.Quiet b s t 195 where
  path : w.Parent b s (parentTrace restart s) t
  memory : t.mem = s.mem
  cursor : t.regs.get .r15 = s.regs.get .r15
  win : t.regs.get .r8 = s.mem.readSize .q (s.regs.get .rsp + 8#64) + (-1#64)
  sameWin : window t = window s

theorem Here.restart_step (h : w.Here b s 611) (z : w.Shared) :
    w.RestartStep b s (execute restart s) := by
  have can : canonical (s.rip + (-416#64)) = true := by
    rw [h.pc,BitVec.add_assoc]
    exact h.active.ready.canonicalAt (i := 195) (by decide)
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,win⟩ := restart_effect s h.live can
  have perm := (h.toCore.grants z (i := 8) (by decide)).1
  have path := h.active.ready.path (fragments w.adx).restartOK h.pc (restart_grants h.live perm) live
  have active := h.active.same path memory
  have location : (execute restart s).rip = w.base + word 195 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    by rw [window,window,stack,memory]⟩

theorem Family.doRestart (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 611) :
    ∃ T, a.Travel S T 3 ∧ ∀ b, w.RestartStep b (S b) (T b) := by
  have next (b : Bool) := (h b).restart_step z
  have l := h false
  have r := h true
  have eq := restart_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute restart (S b))
    (events := fun b => parentTrace restart (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure SuccessStep (w : Session) (b : Bool) (s t : Cpu) : Prop
    extends w.Quiet b s t 627 where
  path : w.Parent b s (parentTrace success s) t
  memory : t.mem = s.mem
  cursor : t.regs.get .r15 = s.regs.get .r15
  ans : t.regs.get .rax = 0#64
  sameWin : window t = window s

theorem Here.success_step (h : w.Here b s 625) (z : w.Shared) :
    w.SuccessStep b s (execute success s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,ans⟩ := success_effect s h.live
  have path := h.active.ready.path (fragments w.adx).successOK h.pc (success_grants) live
  have active := h.active.same path memory
  have location : (execute success s).rip = w.base + word 627 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    ans,
    by rw [window,window,stack,memory]⟩

theorem Family.doSuccess (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 625) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.SuccessStep b (S b) (T b) := by
  have next (b : Bool) := (h b).success_step z
  have l := h false
  have r := h true
  have eq := success_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute success (S b))
    (events := fun b => parentTrace success (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

end Session
end Crypto.Kzg.G1Lincomb.X86_64
