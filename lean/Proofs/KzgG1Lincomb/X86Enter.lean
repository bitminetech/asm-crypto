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

structure InitStartStep (w : Session) (b : Bool) (s t : Cpu) : Prop
    extends w.Quiet b s t 77 where
  path : w.Parent b s (parentTrace initStart s) t
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp) (s.regs.get .rsi)
  cursor : t.regs.get .r15 = s.regs.get .r15
  literal : t.regs.get .r11 = s.rip + 961#64
  zero : t.regs.get .r9 = 0#64
  newValue : factorBase t = s.regs.get .rsi

theorem Here.initStart_step (h : w.Here b s 63) (z : w.Shared) :
    w.InitStartStep b s (execute initStart s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,literal,zero⟩ := initStart_effect s h.live
  have perm := (h.toCore.grants z (i := 0) (by decide)).2
  simp only [word,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at perm
  have path := h.active.ready.path (fragments w.adx).initStartOK h.pc (initStart_grants h.live perm) live
  have stored : w.Stored s (execute initStart s) 0 (s.regs.get .rsi) := ⟨stack,by simpa [word] using memory⟩
  have safe := stored.protected z h.toCore (by decide)
  have active := h.active.step (h.active.ready.keep path) safe
  have location : (execute initStart s).rip = w.base + word 77 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,fun p hp => stored.slot z h.toCore (by decide) p (mt (local_area w.layout.good z.locals (i := 0) (by decide) p) hp)⟩,path,
    memory,
    cursor,
    literal,
    zero,
    by simpa [factorBase,word] using stored.value⟩

theorem Family.doInitStart (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 63) :
    ∃ T, a.Travel S T 3 ∧ ∀ b, w.InitStartStep b (S b) (T b) := by
  have next (b : Bool) := (h b).initStart_step z
  have l := h false
  have r := h true
  have eq := initStart_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute initStart (S b))
    (events := fun b => parentTrace initStart (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ClearStartStep (w : Session) (b : Bool) (s t : Cpu) : Prop
    extends w.Quiet b s t 213 where
  path : w.Parent b s (parentTrace clearStart s) t
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp + 8#64) (s.regs.get .r8)
  cursor : t.regs.get .r15 = 1#64
  literal : t.regs.get .r11 = s.rip + 829#64
  newValue : window t = s.regs.get .r8

theorem Here.clearStart_step (h : w.Here b s 195) (z : w.Shared) :
    w.ClearStartStep b s (execute clearStart s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,literal⟩ := clearStart_effect s h.live
  have perm := (h.toCore.grants z (i := 8) (by decide)).2
  have path := h.active.ready.path (fragments w.adx).clearStartOK h.pc (clearStart_grants h.live perm) live
  have stored : w.Stored s (execute clearStart s) 8 (s.regs.get .r8) := ⟨stack,memory⟩
  have safe := stored.protected z h.toCore (by decide)
  have active := h.active.step (h.active.ready.keep path) safe
  have location : (execute clearStart s).rip = w.base + word 213 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,fun p hp => stored.slot z h.toCore (by decide) p (mt (local_area w.layout.good z.locals (i := 8) (by decide) p) hp)⟩,path,
    memory,
    cursor,
    literal,
    stored.value⟩

theorem Family.doClearStart (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 195) :
    ∃ T, a.Travel S T 3 ∧ ∀ b, w.ClearStartStep b (S b) (T b) := by
  have next (b : Bool) := (h b).clearStart_step z
  have l := h false
  have r := h true
  have eq := clearStart_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute clearStart (S b))
    (events := fun b => parentTrace clearStart (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ClearArgsStep (w : Session) (b : Bool) (s t : Cpu) : Prop
    extends w.Quiet b s t 228 where
  path : w.Parent b s (parentTrace clearArgs s) t
  memory : t.mem = s.mem
  cursor : t.regs.get .r15 = s.regs.get .r15
  literal : t.regs.get .r11 = s.regs.get .r11
  target : t.regs.get .rdi = s.regs.get .r15 * 144#64 + s.regs.get .r14
  zero : t.regs.get .r9 = 0#64
  sameWin : window t = window s

theorem Here.clearArgs_step (h : w.Here b s 213) (z : w.Shared) :
    w.ClearArgsStep b s (execute clearArgs s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,literal,target,zero⟩ := clearArgs_effect s h.live
  have path := h.active.ready.path (fragments w.adx).clearArgsOK h.pc (clearArgs_grants) live
  have active := h.active.same path memory
  have location : (execute clearArgs s).rip = w.base + word 228 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    literal,
    target,
    zero,
    by rw [window,window,stack,memory]⟩

theorem Family.doClearArgs (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 213) :
    ∃ T, a.Travel S T 4 ∧ ∀ b, w.ClearArgsStep b (S b) (T b) := by
  have next (b : Bool) := (h b).clearArgs_step z
  have l := h false
  have r := h true
  have eq := clearArgs_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute clearArgs (S b))
    (events := fun b => parentTrace clearArgs (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure ConvertArgsStep (w : Session) (b : Bool) (s t : Cpu) : Prop
    extends w.Quiet b s t 129 where
  path : w.Parent b s (parentTrace convertArgs s) t
  memory : t.mem = s.mem
  cursor : t.regs.get .r15 = s.regs.get .r15
  first : t.regs.get .rdi = s.mem.readSize .q (s.regs.get .rsp) + (s.regs.get .r15 <<< 5)
  second : t.regs.get .rsi = s.regs.get .r13 + (s.regs.get .r15 <<< 5)
  sameWin : window t = window s
  sameBase : factorBase t = factorBase s

theorem Here.convertArgs_step (h : w.Here b s 110) (z : w.Shared) :
    w.ConvertArgsStep b s (execute convertArgs s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,first,second⟩ := convertArgs_effect s h.live
  have perm := (h.toCore.grants z (i := 0) (by decide)).1
  simp only [word,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at perm
  have path := h.active.ready.path (fragments w.adx).convertArgsOK h.pc (convertArgs_grants h.live perm) live
  have active := h.active.same path memory
  have location : (execute convertArgs s).rip = w.base + word 129 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    first,
    second,
    by rw [window,window,stack,memory],
    by rw [factorBase,factorBase,stack,memory]⟩

theorem Family.doConvertArgs (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 110) :
    ∃ T, a.Travel S T 5 ∧ ∀ b, w.ConvertArgsStep b (S b) (T b) := by
  have next (b : Bool) := (h b).convertArgs_step z
  have l := h false
  have r := h true
  have eq := convertArgs_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute convertArgs (S b))
    (events := fun b => parentTrace convertArgs (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure BucketArgsStep (w : Session) (b : Bool) (s t : Cpu) : Prop
    extends w.Quiet b s t 317 where
  path : w.Parent b s (parentTrace bucketArgs s) t
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp + 16#64) (s.regs.get .rdi * 144#64 + s.regs.get .r14)
  cursor : t.regs.get .r15 = s.regs.get .r15
  first : t.regs.get .rdi = s.regs.get .rdi * 144#64 + s.regs.get .r14
  second : t.regs.get .rsi = s.regs.get .r15 * 144#64 + s.regs.get .rbp
  third : t.regs.get .rdx = s.regs.get .r14
  sameWin : window t = window s
  newValue : pointer t = s.regs.get .rdi * 144#64 + s.regs.get .r14

theorem Here.bucketArgs_step (h : w.Here b s 290) (z : w.Shared) :
    w.BucketArgsStep b s (execute bucketArgs s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,first,second,third⟩ := bucketArgs_effect s h.live
  have perm := (h.toCore.grants z (i := 16) (by decide)).2
  have path := h.active.ready.path (fragments w.adx).bucketArgsOK h.pc (bucketArgs_grants h.live perm) live
  have stored : w.Stored s (execute bucketArgs s) 16 (s.regs.get .rdi * 144#64 + s.regs.get .r14) := ⟨stack,memory⟩
  have safe := stored.protected z h.toCore (by decide)
  have active := h.active.step (h.active.ready.keep path) safe
  have location : (execute bucketArgs s).rip = w.base + word 317 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,fun p hp => stored.slot z h.toCore (by decide) p (mt (local_area w.layout.good z.locals (i := 16) (by decide) p) hp)⟩,path,
    memory,
    cursor,
    first,
    second,
    third,
    stored.kept z h.toCore,
    stored.value⟩

theorem Family.doBucketArgs (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 290) :
    ∃ T, a.Travel S T 7 ∧ ∀ b, w.BucketArgsStep b (S b) (T b) := by
  have next (b : Bool) := (h b).bucketArgs_step z
  have l := h false
  have r := h true
  have eq := bucketArgs_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute bucketArgs (S b))
    (events := fun b => parentTrace bucketArgs (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure RunningArgsStep (w : Session) (b : Bool) (s t : Cpu) : Prop
    extends w.Quiet b s t 393 where
  path : w.Parent b s (parentTrace runningArgs s) t
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp + 16#64) (s.regs.get .r14 + 36864#64)
  cursor : t.regs.get .r15 = s.regs.get .r15
  first : t.regs.get .rdi = s.regs.get .r14 + 36864#64
  second : t.regs.get .rsi = s.regs.get .r15 * 144#64 + s.regs.get .r14
  third : t.regs.get .rdx = s.regs.get .r14
  sameWin : window t = window s
  newValue : pointer t = s.regs.get .r14 + 36864#64

theorem Here.runningArgs_step (h : w.Here b s 366) (z : w.Shared) :
    w.RunningArgsStep b s (execute runningArgs s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,first,second,third⟩ := runningArgs_effect s h.live
  have perm := (h.toCore.grants z (i := 16) (by decide)).2
  have path := h.active.ready.path (fragments w.adx).runningArgsOK h.pc (runningArgs_grants h.live perm) live
  have stored : w.Stored s (execute runningArgs s) 16 (s.regs.get .r14 + 36864#64) := ⟨stack,memory⟩
  have safe := stored.protected z h.toCore (by decide)
  have active := h.active.step (h.active.ready.keep path) safe
  have location : (execute runningArgs s).rip = w.base + word 393 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,fun p hp => stored.slot z h.toCore (by decide) p (mt (local_area w.layout.good z.locals (i := 16) (by decide) p) hp)⟩,path,
    memory,
    cursor,
    first,
    second,
    third,
    stored.kept z h.toCore,
    stored.value⟩

theorem Family.doRunningArgs (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 366) :
    ∃ T, a.Travel S T 6 ∧ ∀ b, w.RunningArgsStep b (S b) (T b) := by
  have next (b : Bool) := (h b).runningArgs_step z
  have l := h false
  have r := h true
  have eq := runningArgs_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute runningArgs (S b))
    (events := fun b => parentTrace runningArgs (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure PartialArgsStep (w : Session) (b : Bool) (s t : Cpu) : Prop
    extends w.Quiet b s t 449 where
  path : w.Parent b s (parentTrace partialArgs s) t
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp + 16#64) (s.regs.get .r14 + 37008#64)
  cursor : t.regs.get .r15 = s.regs.get .r15
  first : t.regs.get .rdi = s.regs.get .r14 + 37008#64
  second : t.regs.get .rsi = s.regs.get .r14 + 36864#64
  third : t.regs.get .rdx = s.regs.get .r14
  sameWin : window t = window s
  newValue : pointer t = s.regs.get .r14 + 37008#64

theorem Here.partialArgs_step (h : w.Here b s 427) (z : w.Shared) :
    w.PartialArgsStep b s (execute partialArgs s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,first,second,third⟩ := partialArgs_effect s h.live
  have perm := (h.toCore.grants z (i := 16) (by decide)).2
  have path := h.active.ready.path (fragments w.adx).partialArgsOK h.pc (partialArgs_grants h.live perm) live
  have stored : w.Stored s (execute partialArgs s) 16 (s.regs.get .r14 + 37008#64) := ⟨stack,memory⟩
  have safe := stored.protected z h.toCore (by decide)
  have active := h.active.step (h.active.ready.keep path) safe
  have location : (execute partialArgs s).rip = w.base + word 449 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,fun p hp => stored.slot z h.toCore (by decide) p (mt (local_area w.layout.good z.locals (i := 16) (by decide) p) hp)⟩,path,
    memory,
    cursor,
    first,
    second,
    third,
    stored.kept z h.toCore,
    stored.value⟩

theorem Family.doPartialArgs (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 427) :
    ∃ T, a.Travel S T 4 ∧ ∀ b, w.PartialArgsStep b (S b) (T b) := by
  have next (b : Bool) := (h b).partialArgs_step z
  have l := h false
  have r := h true
  have eq := partialArgs_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute partialArgs (S b))
    (events := fun b => parentTrace partialArgs (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure TotalArgsStep (w : Session) (b : Bool) (s t : Cpu) : Prop
    extends w.Quiet b s t 507 where
  path : w.Parent b s (parentTrace totalArgs s) t
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp + 16#64) (s.regs.get .rbx)
  cursor : t.regs.get .r15 = s.regs.get .r15
  first : t.regs.get .rdi = s.regs.get .rbx
  second : t.regs.get .rsi = s.regs.get .r14 + 37008#64
  third : t.regs.get .rdx = s.regs.get .r14
  sameWin : window t = window s
  newValue : pointer t = s.regs.get .rbx

theorem Here.totalArgs_step (h : w.Here b s 489) (z : w.Shared) :
    w.TotalArgsStep b s (execute totalArgs s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,first,second,third⟩ := totalArgs_effect s h.live
  have perm := (h.toCore.grants z (i := 16) (by decide)).2
  have path := h.active.ready.path (fragments w.adx).totalArgsOK h.pc (totalArgs_grants h.live perm) live
  have stored : w.Stored s (execute totalArgs s) 16 (s.regs.get .rbx) := ⟨stack,memory⟩
  have safe := stored.protected z h.toCore (by decide)
  have active := h.active.step (h.active.ready.keep path) safe
  have location : (execute totalArgs s).rip = w.base + word 507 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,fun p hp => stored.slot z h.toCore (by decide) p (mt (local_area w.layout.good z.locals (i := 16) (by decide) p) hp)⟩,path,
    memory,
    cursor,
    first,
    second,
    third,
    stored.kept z h.toCore,
    stored.value⟩

theorem Family.doTotalArgs (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 489) :
    ∃ T, a.Travel S T 4 ∧ ∀ b, w.TotalArgsStep b (S b) (T b) := by
  have next (b : Bool) := (h b).totalArgs_step z
  have l := h false
  have r := h true
  have eq := totalArgs_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute totalArgs (S b))
    (events := fun b => parentTrace totalArgs (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure TwiceArgsStep (w : Session) (b : Bool) (s t : Cpu) : Prop
    extends w.Quiet b s t 571 where
  path : w.Parent b s (parentTrace twiceArgs s) t
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp + 16#64) (s.regs.get .rbx)
  cursor : t.regs.get .r15 = s.regs.get .r15
  first : t.regs.get .rdi = s.regs.get .rbx
  second : t.regs.get .rsi = s.regs.get .rbx
  third : t.regs.get .rdx = s.regs.get .r14
  sameWin : window t = window s
  newValue : pointer t = s.regs.get .rbx

theorem Here.twiceArgs_step (h : w.Here b s 557) (z : w.Shared) :
    w.TwiceArgsStep b s (execute twiceArgs s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,first,second,third⟩ := twiceArgs_effect s h.live
  have perm := (h.toCore.grants z (i := 16) (by decide)).2
  have path := h.active.ready.path (fragments w.adx).twiceArgsOK h.pc (twiceArgs_grants h.live perm) live
  have stored : w.Stored s (execute twiceArgs s) 16 (s.regs.get .rbx) := ⟨stack,memory⟩
  have safe := stored.protected z h.toCore (by decide)
  have active := h.active.step (h.active.ready.keep path) safe
  have location : (execute twiceArgs s).rip = w.base + word 571 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,fun p hp => stored.slot z h.toCore (by decide) p (mt (local_area w.layout.good z.locals (i := 16) (by decide) p) hp)⟩,path,
    memory,
    cursor,
    first,
    second,
    third,
    stored.kept z h.toCore,
    stored.value⟩

theorem Family.doTwiceArgs (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 557) :
    ∃ T, a.Travel S T 4 ∧ ∀ b, w.TwiceArgsStep b (S b) (T b) := by
  have next (b : Bool) := (h b).twiceArgs_step z
  have l := h false
  have r := h true
  have eq := twiceArgs_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute twiceArgs (S b))
    (events := fun b => parentTrace twiceArgs (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

structure BucketCopyStep (w : Session) (b : Bool) (s t : Cpu) : Prop
    extends w.Quiet b s t 330 where
  path : w.Parent b s (parentTrace bucketCopy s) t
  memory : t.mem = s.mem
  cursor : t.regs.get .r15 = s.regs.get .r15
  zero : t.regs.get .r9 = 0#64
  first : t.regs.get .rdi = s.mem.readSize .q (s.regs.get .rsp + 16#64)
  sameWin : window t = window s

theorem Here.bucketCopy_step (h : w.Here b s 322) (z : w.Shared) :
    w.BucketCopyStep b s (execute bucketCopy s) := by
  obtain ⟨live,memory,pos,stack,result,points,count,buf,temp,cursor,zero,first⟩ := bucketCopy_effect s h.live
  have perm := (h.toCore.grants z (i := 16) (by decide)).1
  have path := h.active.ready.path (fragments w.adx).bucketCopyOK h.pc (bucketCopy_grants h.live perm) live
  have active := h.active.same path memory
  have location : (execute bucketCopy s).rip = w.base + word 330 := by
    rw [pos,h.pc,BitVec.add_assoc] <;> rfl
  exact ⟨⟨⟨⟨active,live,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    zero,
    first,
    by rw [window,window,stack,memory]⟩

theorem Family.doBucketCopy (a : Family w) (z : w.Shared) (h : ∀ b, w.Here b (S b) 322) :
    ∃ T, a.Travel S T 2 ∧ ∀ b, w.BucketCopyStep b (S b) (T b) := by
  have next (b : Bool) := (h b).bucketCopy_step z
  have l := h false
  have r := h true
  have eq := bucketCopy_public (l.pcEq r) (l.spEq r.toCore) l.live r.live
  exact ⟨_,a.local_path (S := S) (T := fun b => execute bucketCopy (S b))
    (events := fun b => parentTrace bucketCopy (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩

end Session
end Crypto.Kzg.G1Lincomb.X86_64
