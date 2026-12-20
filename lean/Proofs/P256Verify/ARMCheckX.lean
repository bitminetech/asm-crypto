import Proofs.P256Verify.ARMSlotAccess

namespace Crypto.P256.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Sign (order reduceOrder reduceOrder_value bit64)
open Sign.ARM64 (reduction fetchWords fetch_effect reduction_effect Kept Ready)
open Crypto.ARM64.Imported (runDecoded)
open ECDH.ARM64 (run_append Reads)
open Crypto.P256.PointLoad.ARM64 (limbs)

def prefixX := fetchWords 480 ++ reduction

structure CompareStart (base : BitVec 64) (s : State) : Prop where
  context : ScalarContext base (s.sp) (s.readReg64 .x26) s
  pc : s.pc = base + 656#64
  live : s.status = .Running

structure ReducedX (s t : State) : Prop where
  value : (limbs t).value = (readLimbs s.mem (s.sp + 480#64)).value % order
  pc : t.pc = s.pc + 52#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  output : t.readReg64 .x22 = s.readReg64 .x22
  live : t.status = .Running
  platform : t.readReg64 .x18 = s.readReg64 .x18

variable {base s t y z}
attribute [local irreducible] runDecoded

theorem ComparedInput.start (p : ComparedInput base s t y z)
    (h : ScalarContext base (s.sp) (s.readReg64 .x26) s) :
    CompareStart base t := by
  refine ⟨?_,p.pc,p.live⟩
  rw [p.stack,p.pool]
  exact h.transfer p.stable (by rw [← p.stack];exact p.context.mul.window)

theorem CompareStart.ready (h : CompareStart base s) : Ready s :=
  ⟨h.live,h.context.read_pool,h.context.order_words⟩

theorem CompareStart.reduced (h : CompareStart base s) : ReducedX s (runDecoded prefixX s) := by
  let u := runDecoded (fetchWords 480) s
  let v := runDecoded reduction u
  have hf : limbs u = readLimbs s.mem (s.sp + 480#64) ∧ Kept 12 s u :=
    fetch_effect s 480 (h.context.read_slot 480 (by decide))
  have f := hf.2
  have hc : limbs v = reduceOrder (limbs u) ∧ Kept 40 u v := reduction_effect u (f.ready h.ready)
  have c := hc.2
  rw [prefixX,run_append]
  change ReducedX s v
  refine ⟨?_,?_,c.memory.trans f.memory,c.stack.trans f.stack,
    (c.saved 22 (by decide) (by decide)).trans (f.saved 22 (by decide) (by decide)),c.live.trans (f.live.trans h.live),
    (c.saved 18 (by decide) (by decide)).trans (f.saved 18 (by decide) (by decide))⟩
  · rw [hc.1,reduceOrder_value,show PublicKey.order = order from rfl,hf.1]
  · rw [c.pc,f.pc,BitVec.add_assoc];rfl

structure CheckedX (s t : State) (b : Bool) : Prop where
  flag : t.readReg64 .x23 = bit64 b
  pc : t.pc = s.pc + 100#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  output : t.readReg64 .x22 = s.readReg64 .x22
  live : t.status = .Running
  platform : t.readReg64 .x18 = s.readReg64 .x18

theorem CompareStart.checked (h : CompareStart base s) :
    CheckedX s (runDecoded checkX s)
      ((readLimbs s.mem (s.sp + 480#64)).value % order ==
       (readLimbs s.mem (s.sp + 544#64)).value) := by
  have p := h.reduced
  have c := compare_effect (runDecoded prefixX s) (by rw [p.memory,p.stack];exact h.context.read_slot 544 (by decide))
  change CheckedX s (runDecoded (prefixX ++ compareR) s) _
  rw [run_append]
  refine ⟨?_,?_,c.memory.trans p.memory,c.stack.trans p.stack,c.output.trans p.output,c.live.trans p.live,c.platform.trans p.platform⟩
  · rw [c.flag,p.value,p.memory,p.stack]
  · rw [c.pc,p.pc,BitVec.add_assoc];rfl

end Crypto.P256.Verify.ARM64
