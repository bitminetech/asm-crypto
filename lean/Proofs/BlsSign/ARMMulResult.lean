import Proofs.BlsSign.ARMMulEntry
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

structure Multiplied (l : Layout) (base : Address) (fast : Bool) (a s : State) : Prop where
  exit : Exit fast a s
  effect : Hashed l (a.sp) 3136 a.mem s.mem
  product : Product l (inputKey l a) s.mem
  pc : s.pc = base + BitVec.ofNat 64 CallSite.compress.start
  slot : s.readReg64 .x23 = l.work.base
  output : s.readReg64 .x22 = l.output

theorem Multiplied.view (h : Multiplied l base fast a s) : View l a s :=
  ⟨h.effect.access,fun p z _ k => h.effect.frame p z k⟩

theorem ReadyMul.result (x : ReadyMul l base a s) (h : MulEffect s t) :
    Product l (inputKey l a) t.mem := by
  have result := h.result
  rw [x.args.output,BlsG2Mul.ARM64.inputScalar,x.args.scalar,BlsG2Mul.ARM64.inputPoint,x.args.input] at result
  exact x.factors.multiply result

theorem Advance.product {u : State} (p : Entry l msg dst base a) (fits : l.fits)
    (x : Advance l base fast a s) (e : Entered .mul base s u)
    (entry : u = entered .mul s) (h : MulEffect u t) : Multiplied l base fast a t := by
  have room := p.inputs.room
  obtain ⟨ready,keep⟩ := x.ready room fits e
  have args := ready.args
  have frame := h.outside
  rw [args.output,args.stack] at frame
  obtain ⟨full,same⟩ := ready.effect.then_mul room fits (by decide : 128 + 2720 ≤ 3136) h.access frame
  have saved := x.exit.saved.trans ((keep.trans (same.sub (fun _ z =>
    (room.narrow (by decide : 128 ≤ 3136)).sub (by decide : 128 ≤ 128) z))).sub (fun _ z =>
      (room.narrow (by decide : 128 ≤ 3136)).sub (by decide : 96 ≤ 128) z))
  refine ⟨?_,full,ready.result h,h.pc.trans args.link,h.slot.trans (e.slot.trans x.slot),
    h.output.trans (e.point.trans x.output)⟩
  obtain ⟨reg,vec,fpsr,tp⟩ := entered_fixed .mul s
  rw [← entry] at reg vec fpsr tp
  obtain ⟨vectors,flags,thread,platform⟩ := h.platform
  have all := vectors.trans vec
  exact ⟨x.exit.valid,h.stack.trans args.stack,saved,p.aligned,h.live,
    fun i => full.access.reads _ _ (p.read i),platform.trans (reg.trans x.exit.platform),
    (BlsXmd.ARM64.vector_registers all).trans x.exit.vectors,
    fun slow => all.trans (x.exit.scalar slow),flags.trans (fpsr.trans x.exit.fpsr),
    thread.trans (tp.trans x.exit.threadPointer)⟩

#print axioms Multiplied.view
#print axioms ReadyMul.result
#print axioms Advance.product

end Crypto.BlsSign.ARM64.Stages
