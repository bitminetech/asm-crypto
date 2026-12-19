import Proofs.BlsSign.Finish
import Proofs.BlsSign.RISCVSigned
import Proofs.BlsSign.RISCVCompressNative
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.BlsSkToPk.RISCV64 (secretOut)
open Crypto.BlsXmd.ARM64 (Same)
theorem Multiplied.signed {u : CPU} (p : Entry l msg dst base a) (fits : l.fits)
    (x : Multiplied l base a s) (e : Entered .compress base s u)
    (h : CompressEffect u t) : Signed l base a t := by
  have room := p.inputs.room
  obtain ⟨ready,keep⟩ := x.ready room fits e
  have args := ready.args
  have frame := h.outside
  rw [args.output,args.stack] at frame
  have encoded := h.bytes
  rw [args.output,args.input] at encoded
  obtain ⟨full,same⟩ := ready.product.finish room fits (by decide : 144 + 1968 ≤ 3232)
    ready.effect encoded h.access frame
  have saved := x.exit.saved.trans ((keep.trans (same.sub (fun _ z =>
    (room.narrow (by decide : 144 ≤ 3232)).sub (by decide : 144 ≤ 144) z))).sub (fun _ z =>
      (room.narrow (by decide : 144 ≤ 3232)).sub (by decide : 112 ≤ 144) z))
  refine ⟨?_,h.pc.trans args.link,full⟩
  exact ⟨x.exit.valid,h.stack.trans args.stack,saved,
    h.gp.trans (e.gp.trans x.exit.gp),h.tp.trans (e.tp.trans x.exit.tp)⟩

#print axioms Multiplied.signed

end Crypto.BlsSign.RISCV64.Stages
