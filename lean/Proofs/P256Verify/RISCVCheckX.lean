import Proofs.P256Verify.RISCVSlotAccess

namespace Crypto.P256.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Sign (order reduceOrder reduceOrder_value bit64)
open Sign.RISCV64 (reduction fetchWords fetch_effect reduction_effect scalarWords Fetched Kept fetched_table run_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

def prefixX := fetchWords 480 2 ++ reduction

structure CompareStart (base : BitVec 64) (s : CPU) : Prop where
  context : ScalarContext base (s.reg 2) (s.reg 25) s
  pc : s.pc = base + 1610#64

structure ReducedX (s t : CPU) : Prop where
  value : (scalarWords t).value = (readLimbs s.mem (s.reg 2 + 480#64)).value % order
  pc : t.pc = s.pc + 142#64
  memory : t.mem = s.mem
  stack : t.reg 2 = s.reg 2
  output : t.reg 20 = s.reg 20

variable {base s t y z}
attribute [local irreducible] runOps

theorem ComparedInput.start (p : ComparedInput base s t y z)
    (h : ScalarContext base (s.reg 2) (s.reg 25) s) :
    CompareStart base t := by
  refine ⟨?_,p.pc⟩
  rw [p.stack,p.pool]
  exact h.transfer p.stable (by rw [← p.stack];exact p.context.mul.window)

theorem CompareStart.reduced (h : CompareStart base s) : ReducedX s (runOps prefixX s) := by
  let u := runOps (fetchWords 480 2) s
  let v := runOps reduction u
  have f : Fetched s u 480 2 := fetch_effect s 480 2
  have hc : scalarWords v = reduceOrder (scalarWords u) ∧ Kept 134 u v :=
    reduction_effect u (fetched_table f h.context.order_words)
  have c := hc.2
  rw [prefixX,run_append]
  change ReducedX s v
  refine ⟨?_,?_,c.memory.trans f.memory,c.stack.trans f.stack,
    c.r20.trans f.selected⟩
  · rw [hc.1,reduceOrder_value,show PublicKey.order = order from rfl,f.words]
    rfl
  · rw [c.pc,f.pc,BitVec.add_assoc];rfl

structure CheckedX (s t : CPU) (b : Bool) : Prop where
  flag : t.reg 21 = bit64 b
  pc : t.pc = s.pc + 188#64
  memory : t.mem = s.mem
  stack : t.reg 2 = s.reg 2
  output : t.reg 20 = s.reg 20

theorem CompareStart.checked (h : CompareStart base s) :
    CheckedX s (runOps checkX s)
      ((readLimbs s.mem (s.reg 2 + 480#64)).value % order ==
       (readLimbs s.mem (s.reg 2 + 544#64)).value) := by
  have p := h.reduced
  have c := compare_effect (runOps prefixX s)
  change CheckedX s (runOps (prefixX ++ compareR) s) _
  rw [run_append]
  refine ⟨?_,?_,c.memory.trans p.memory,c.stack.trans p.stack,c.output.trans p.output⟩
  · rw [c.flag,p.value,p.memory,p.stack]
  · rw [c.pc,p.pc,BitVec.add_assoc];rfl

end Crypto.P256.Verify.RISCV64
