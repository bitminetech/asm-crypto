import Proofs.BlsSign.Finish
import Proofs.BlsSign.X86Signed
import Proofs.BlsSign.X86CompressNative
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
theorem Multiplied.signed {u : Cpu} (p : Entry l msg dst base fast auth a) (fits : l.fits)
    (x : Multiplied l base a s) (e : Entered fast base .compress s u)
    (h : CompressEffect u t) : Signed l base a t := by
  have room := p.inputs.room
  obtain ⟨ready,keep⟩ := x.ready room fits e
  have args := ready.args
  have frame := h.outside
  rw [args.output,args.stack] at frame
  have encoded := h.bytes
  rw [args.output,args.input] at encoded
  obtain ⟨full,same⟩ := ready.product.finish room fits (by decide : 96 + 1784 ≤ 2904)
    ready.effect encoded h.access frame
  have saved := x.exit.saved.trans ((keep.trans (same.sub (fun _ z =>
    (room.narrow (by decide : 96 ≤ 2904)).sub (by decide : 88 ≤ 96) z))).sub (fun _ z =>
      (room.narrow (by decide : 88 ≤ 2904)).sub (by decide : 48 ≤ 88) z))
  refine ⟨?_,h.pc.trans args.link,full⟩
  have link : Same (byteView a.mem) (byteView t.mem) (linkSlot a) :=
    fun q hit => full.frame q (fun z => p.link.scratch q ⟨room.valid.inside q z,hit⟩)
      (fun z => p.link.output q ⟨z,hit⟩) (fun z => p.link.stack q ⟨z,hit⟩)
  refine ⟨x.exit.valid,?_,saved,h.live,?_,p.link.target⟩
  · rw [h.stack,args.stack,savedAt];bv_omega
  · rw [Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64]
    simpa [linkSlot,BlsXmd.ARM64.addr] using link.word p.link.valid 0 (by change 0+8 ≤ 8;decide)

#print axioms Multiplied.signed

end Crypto.BlsSign.X86_64.Stages
