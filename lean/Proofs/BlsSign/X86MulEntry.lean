import Proofs.BlsSign.X86Advance
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.X86_64.Stages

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

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Cpu} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
variable {auth : Authority}
variable {ra rb : Authority}
open Crypto.BlsSkToPk.X86_64 (secretOut)
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)

def mulBase (fast : Bool) (base : Address) := CallSite.mul.target fast base

structure MulArgs (l : Layout) (base : Address) (fast : Bool) (a s : Cpu) : Prop where
  pc : s.rip = mulBase fast base
  link : s.mem.readSize .q (s.regs.get .rsp) = base + 113#64
  input : BlsG2Mul.Standard.X86_64.point s = l.temp
  scalar : BlsG2Mul.Standard.X86_64.scalarPtr s = savedAt (a.regs.get .rsp) 88
  output : BlsG2Mul.Standard.X86_64.output s = l.product
  stack : s.regs.get .rsp = savedAt (a.regs.get .rsp) 96
  live : s.ms = none

structure ReadyMul (l : Layout) (base : Address) (fast : Bool) (a s : Cpu) : Prop where
  args : MulArgs l base fast a s
  factors : Factors l (inputKey l a) (savedAt (a.regs.get .rsp) 88) (byteView s.mem)
  effect : Hashed l (a.regs.get .rsp) 2904 (byteView a.mem) (byteView s.mem)

theorem ReadyMul.view (h : ReadyMul l base fast a s) : View l a s :=
  ⟨h.effect.access,fun p z _ k => h.effect.frame p z k⟩

theorem MulArgs.same (x : MulArgs l base fast a s) (y : MulArgs l base fast b t)
    (stack : a.regs.get .rsp = b.regs.get .rsp) : BlsG2Mul.Standard.X86_64.Same s t :=
  ⟨x.stack.trans (by rw [stack];exact y.stack.symm),x.input.trans y.input.symm,
    x.scalar.trans (by rw [stack];exact y.scalar.symm),x.output.trans y.output.symm,x.link.trans y.link.symm⟩

theorem Advance.ready (x : Advance l base a s) (room : Space l (a.regs.get .rsp) 2904)
    (fits : l.fits) (e : Entered fast base .mul s t) :
    ReadyMul l base fast a t ∧ Same (byteView s.mem) (byteView t.mem) (stackRegion (a.regs.get .rsp) 88) := by
  have args : MulArgs l base fast a t :=
    ⟨e.pc,e.link,e.first.trans x.slot,e.second.trans x.exit.stack,
      e.third.trans (congrArg (· + 288) x.slot),by rw [e.stack,x.exit.stack,BitVec.sub_sub];rfl,e.live⟩
  have keep := push_keep e room x.exit.stack
  have out := push_frame e room x.exit.stack
  have work : Same (byteView s.mem) (byteView t.mem) l.work :=
    fun p hit => out p (fun z => room.scratch p ⟨z,room.valid.inside p hit⟩)
  exact ⟨⟨args,x.factors.keep room fits (by decide) (by decide) work keep,
    ⟨byte_retained _ _,fun p w k => (out p k).trans (x.effect.frame p w k)⟩⟩,keep⟩

#print axioms ReadyMul.view
#print axioms MulArgs.same
#print axioms Advance.ready

end Crypto.BlsSign.X86_64.Stages
