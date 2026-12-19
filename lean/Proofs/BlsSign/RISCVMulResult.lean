import Proofs.BlsSign.RISCVMulEntry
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

structure Multiplied (l : Layout) (base : Address) (a s : CPU) : Prop where
  exit : Exit a s
  effect : Hashed l (a.reg 2) 3232 a.mem s.mem
  product : Product l (inputKey l a) s.mem
  pc : s.pc = base + BitVec.ofNat 64 CallSite.compress.start
  slot : s.reg 21 = l.work.base
  output : s.reg 20 = l.output

theorem Multiplied.view (h : Multiplied l base a s) : View l a s :=
  ⟨h.effect.access,fun p z _ k => h.effect.frame p z k⟩

theorem ReadyMul.result (x : ReadyMul l base a s) (h : MulEffect s t) :
    Product l (inputKey l a) t.mem := by
  have result := h.result
  rw [x.args.output,BlsG2Mul.Standard.RISCV64.inputScalar,x.args.scalar,BlsG2Mul.Standard.RISCV64.inputPoint,x.args.input] at result
  exact x.factors.multiply result

theorem Advance.product {u : CPU} (p : Entry l msg dst base a) (fits : l.fits)
    (x : Advance l base a s) (e : Entered .mul base s u)
    (h : MulEffect u t) : Multiplied l base a t := by
  have room := p.inputs.room
  obtain ⟨ready,keep⟩ := x.ready room fits e
  have args := ready.args
  have frame := h.outside
  rw [args.output,args.stack] at frame
  obtain ⟨full,same⟩ := ready.effect.then_mul room fits (by decide : 144 + 2752 ≤ 3232) h.access frame
  have saved := x.exit.saved.trans ((keep.trans (same.sub (fun _ z =>
    (room.narrow (by decide : 144 ≤ 3232)).sub (by decide : 144 ≤ 144) z))).sub (fun _ z =>
      (room.narrow (by decide : 144 ≤ 3232)).sub (by decide : 112 ≤ 144) z))
  refine ⟨?_,full,ready.result h,h.pc.trans args.link,h.slot.trans (e.slot.trans x.slot),
    h.output.trans (e.point.trans x.output)⟩
  exact ⟨x.exit.valid,h.stack.trans args.stack,saved,
    h.gp.trans (e.gp.trans x.exit.gp),h.tp.trans (e.tp.trans x.exit.tp)⟩

#print axioms Multiplied.view
#print axioms ReadyMul.result
#print axioms Advance.product

end Crypto.BlsSign.RISCV64.Stages
