import Proofs.BlsHashToG2.X86EncRun
import Proofs.BlsHashToG2.X86EncRunADX
import Proofs.BlsHashToG2.X86Writing

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.X86_64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open X86
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsXmd.X86_64 (rd)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : Cpu} {fast : Bool}


open Crypto.BlsXmd.X86_64 (record)
variable {ra rb : Authority}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.BlsFpToBytes.X86_64

def EncoderInstall (fast : Bool) (base : Val) (auth : Authority) (s : Cpu) :=
  if fast then ADX.HashCaller.Install base auth s else StandardCall.HashCaller.Install base auth s

structure EncoderReady (fast : Bool) (l : Layout) (top base : Val) (auth : Authority)
    (i : Fin 4) (s : Cpu) : Prop where
  geometry : Area l top 3064 48 248 8 280
  pc : s.rip = base
  first : s.regs.get .rdi = (chunk (savedAt top 248) i).base
  second : s.regs.get .rsi = (chunk l.output i).base
  sp : s.regs.get .rsp = savedAt top 256
  valid : BlsFpNeg.Valid (fieldAt (byteView s.mem) (savedAt top 248) i)
  address : (savedAt top 248).toNat % 8 = 0
  aligned : (s.regs.get .rsp).toNat % 16 = 8
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  live : s.ms = none
  install : EncoderInstall fast base auth s

variable {top : Val} {i : Fin 4} {log : List Event}

inductive EncoderRun (l : Layout) (top base : Val) (ra : Authority) (i : Fin 4) (s : Cpu) :
    Bool → List Event → Cpu → Prop where
  | standard {u e} {h : StandardCall.HashCaller.Ready l top base ra i s}
      (r : StandardCall.HashCaller.Run h e u) : EncoderRun l top base ra i s false e u
  | adx {u e} {h : ADX.HashCaller.Ready l top base ra i s}
      (r : ADX.HashCaller.Run h e u) : EncoderRun l top base ra i s true e u

theorem EncoderRun.back (r : EncoderRun l top base ra i s fast log t)
    {m : Arm64.Memory} (h : Packing l top 3064 248 i.val m (byteView s.mem)) :
    Packing l top 3064 248 (i.val+1) m (byteView t.mem) ∧
    Same (byteView s.mem) (byteView t.mem) (stackRegion top 248) ∧
    t.ms = none ∧ t.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧ t.rip = s.mem.readSize .q (s.regs.get .rsp) := by
  cases r with
  | standard z => exact ⟨(z.advance h).1,(z.advance h).2,z.live,z.stack,z.output,z.pc⟩
  | adx z => exact ⟨(z.advance h).1,(z.advance h).2,z.live,z.stack,z.output,z.pc⟩

def encBound := max StandardCall.stepBound ADX.stepBound

theorem encoder_pair (a : EncoderReady fast l top base ra i s) (b : EncoderReady fast l top base rb i t)
    (link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)) :
    ∃ u v e, List.length e ≤ encBound ∧ EncoderRun l top base ra i s fast e u ∧
      EncoderRun l top base rb i t fast e v := by
  cases fast
  · have x : StandardCall.HashCaller.Ready l top base ra i s :=
      ⟨a.geometry,a.pc,a.first,a.second,a.sp,a.valid,a.address,a.aligned,a.link,a.live,a.install⟩
    have y : StandardCall.HashCaller.Ready l top base rb i t :=
      ⟨b.geometry,b.pc,b.first,b.second,b.sp,b.valid,b.address,b.aligned,b.link,b.live,b.install⟩
    obtain ⟨u,v,e,n,r,z⟩ := StandardCall.HashCaller.pair x y link
    exact ⟨u,v,e,Nat.le_trans n (Nat.le_max_left _ _),.standard r,.standard z⟩
  · have x : ADX.HashCaller.Ready l top base ra i s :=
      ⟨a.geometry,a.pc,a.first,a.second,a.sp,a.valid,a.address,a.aligned,a.link,a.live,a.install⟩
    have y : ADX.HashCaller.Ready l top base rb i t :=
      ⟨b.geometry,b.pc,b.first,b.second,b.sp,b.valid,b.address,b.aligned,b.link,b.live,b.install⟩
    obtain ⟨u,v,e,n,r,z⟩ := ADX.HashCaller.pair x y link
    exact ⟨u,v,e,Nat.le_trans n (Nat.le_max_right _ _),.adx r,.adx z⟩

#print axioms EncoderRun.back
#print axioms encoder_pair

end Crypto.BlsHashToG2.X86_64.Stages
