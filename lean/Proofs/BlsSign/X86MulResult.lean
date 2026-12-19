import Proofs.BlsSign.X86MulEntry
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

structure Multiplied (l : Layout) (base : Address) (a s : Cpu) : Prop where
  exit : Exit a s
  effect : Hashed l (a.regs.get .rsp) 2904 (byteView a.mem) (byteView s.mem)
  product : Product l (inputKey l a) (byteView s.mem)
  pc : s.rip = base + BitVec.ofNat 64 CallSite.compress.start
  slot : s.regs.get .r14 = l.work.base
  output : s.regs.get .r13 = l.output

theorem Multiplied.view (h : Multiplied l base a s) : View l a s :=
  ⟨h.effect.access,fun p z _ k => h.effect.frame p z k⟩

theorem ReadyMul.result (x : ReadyMul l base fast a s) (h : MulEffect s t) :
    Product l (inputKey l a) (byteView t.mem) := by
  have result := h.result
  rw [x.args.output,BlsG2Mul.Standard.X86_64.inputScalar,x.args.scalar,BlsG2Mul.Standard.X86_64.inputPoint,x.args.input] at result
  have read (p : Address) : Crypto.P256.ModMul.X86_64.readLimbs s.mem p =
      Crypto.P256.ModAdd.ARM64.readLimbs (byteView s.mem) p := by
    simp only [Crypto.P256.ModMul.X86_64.readLimbs, Crypto.P256.ModAdd.ARM64.readLimbs,
      Crypto.X86_64.byteView_read64]
  rw [read] at result
  exact x.factors.multiply result

theorem Advance.product {u : Cpu} (p : Entry l msg dst base fast auth a) (fits : l.fits)
    (x : Advance l base a s) (e : Entered fast base .mul s u)
    (h : MulEffect u t) : Multiplied l base a t := by
  have room := p.inputs.room
  obtain ⟨ready,keep⟩ := x.ready room fits e
  have args := ready.args
  have frame := h.outside
  rw [args.output,args.stack] at frame
  obtain ⟨full,same⟩ := ready.effect.then_mul room fits (by decide : 96 + 2616 ≤ 2904) h.access frame
  have saved := x.exit.saved.trans ((keep.trans (same.sub (fun _ z =>
    (room.narrow (by decide : 96 ≤ 2904)).sub (by decide : 88 ≤ 96) z))).sub (fun _ z =>
      (room.narrow (by decide : 88 ≤ 2904)).sub (by decide : 48 ≤ 88) z))
  refine ⟨?_,full,ready.result h,h.pc.trans args.link,h.slot.trans (e.slot.trans x.slot),
    h.output.trans (e.point.trans x.output)⟩
  have link : Same (byteView a.mem) (byteView t.mem) (linkSlot a) :=
    fun q hit => full.frame q (fun z => p.link.scratch q ⟨room.valid.inside q z,hit⟩)
      (fun z => p.link.stack q ⟨z,hit⟩)
  refine ⟨x.exit.valid,?_,saved,h.live,?_,p.link.target⟩
  · rw [h.stack,args.stack,savedAt];bv_omega
  · rw [Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64]
    simpa [linkSlot,BlsXmd.ARM64.addr] using link.word p.link.valid 0 (by change 0+8 ≤ 8;decide)

#print axioms Multiplied.view
#print axioms ReadyMul.result
#print axioms Advance.product

end Crypto.BlsSign.X86_64.Stages
