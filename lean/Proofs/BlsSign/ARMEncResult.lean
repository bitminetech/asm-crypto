import Proofs.BlsSign.Finish
import Proofs.BlsSign.ARMSigned
import Proofs.BlsSign.ARMCompressNative
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.ARM64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.BlsSkToPk.ARM64 (secretOut)
open Crypto.BlsXmd.ARM64 (Same)
theorem Multiplied.signed {u : State} (p : Entry l msg dst base a) (fits : l.fits)
    (x : Multiplied l base fast a s) (e : Entered .compress base s u)
    (entry : u = entered .compress s) (h : CompressEffect u t) : Signed l base fast a t := by
  have room := p.inputs.room
  obtain ⟨ready,keep⟩ := x.ready room fits e
  have args := ready.args
  have frame := h.outside
  rw [args.output,args.stack] at frame
  have encoded := h.bytes
  rw [args.output,args.input] at encoded
  obtain ⟨full,same⟩ := ready.product.finish room fits (by decide : 128 + 1856 ≤ 3136)
    ready.effect encoded h.access frame
  have saved := x.exit.saved.trans ((keep.trans (same.sub (fun _ z =>
    (room.narrow (by decide : 128 ≤ 3136)).sub (by decide : 128 ≤ 128) z))).sub (fun _ z =>
      (room.narrow (by decide : 128 ≤ 3136)).sub (by decide : 96 ≤ 128) z))
  refine ⟨?_,h.pc.trans args.link,full⟩
  obtain ⟨reg,vec,fpsr,tp⟩ := entered_fixed .compress s
  rw [← entry] at reg vec fpsr tp
  obtain ⟨regs,vectors,flags,thread⟩ := h.platform
  have all := vectors.trans vec
  exact ⟨x.exit.valid,h.stack.trans args.stack,saved,p.aligned,h.live,
    fun i => full.access.reads _ _ (p.read i),(regs 18#5 (by decide)).trans (reg.trans x.exit.platform),
    (BlsXmd.ARM64.vector_registers all).trans x.exit.vectors,
    fun slow => all.trans (x.exit.scalar slow),flags.trans (fpsr.trans x.exit.fpsr),
    thread.trans (tp.trans x.exit.threadPointer)⟩

#print axioms Multiplied.signed

end Crypto.BlsSign.ARM64.Stages
