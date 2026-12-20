import Proofs.P256Verify.X86SlotAccess

namespace Crypto.P256.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Sign (order reduceOrder reduceOrder_value bit64)
open Sign.X86_64 (reduction fetchWords fetch_effect reduction_effect Fetched Reduced fetched_table)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.PointLoad.X86_64 (limbs)

def prefixX := fetchWords 480 ++ reduction

structure CompareStart (base : BitVec 64) (a : Authority) (s : Cpu) : Prop where
  context : ScalarContext base a (s.regs.get .rsp) (s.regs.get .r15) s
  pc : s.rip = base + 980#64
  live : s.ms = none
  zero : s.regs.get .rbp = 0#64

structure ReducedX (s t : Cpu) : Prop where
  value : (limbs t).value = (readLimbs (byteView s.mem) (s.regs.get .rsp + 480#64)).value % order
  pc : t.rip = s.rip + 75#64
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbx = s.regs.get .rbx
  live : t.ms = none
  zero : t.regs.get .rbp = 0#64

variable {base a s t y z}
attribute [local irreducible] runOps

theorem ComparedInput.start (p : ComparedInput base a s t y z)
    (h : ScalarContext base a (s.regs.get .rsp) (s.regs.get .r15) s) (zero : s.regs.get .rbp = 0#64) :
    CompareStart base a t := by
  refine ⟨?_,p.pc,p.live,p.flag.trans zero⟩
  rw [p.stack,p.pool]
  exact h.transfer p.stable

theorem CompareStart.reduced (h : CompareStart base a s) : ReducedX s (runOps prefixX s) := by
  let u := runOps (fetchWords 480) s
  let v := runOps reduction u
  have f : Fetched s u 480 := fetch_effect s 480 h.live
  have c : Reduced u v := reduction_effect u f.live (fetched_table f h.context.order_words)
  rw [prefixX,execute_append]
  change ReducedX s v
  refine ⟨?_,?_,c.memory.trans f.memory,(c.regs .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (f.saved .rsp (by decide) (by decide) (by decide) (by decide)),
    (c.regs .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (f.saved .rbx (by decide) (by decide) (by decide) (by decide)),c.live,
    ((c.regs .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (f.saved .rbp (by decide) (by decide) (by decide) (by decide))).trans h.zero⟩
  · rw [c.words,reduceOrder_value,show PublicKey.order = order from rfl,f.words]
    rfl
  · rw [c.pc,f.pc,BitVec.add_assoc];rfl

structure CheckedX (s t : Cpu) (b : Bool) : Prop where
  flag : t.regs.get .rbp = bit64 b
  pc : t.rip = s.rip + 120#64
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbx = s.regs.get .rbx
  live : t.ms = none

theorem CompareStart.checked (h : CompareStart base a s) :
    CheckedX s (runOps checkX s)
      ((readLimbs (byteView s.mem) (s.regs.get .rsp + 480#64)).value % order ==
       (readLimbs (byteView s.mem) (s.regs.get .rsp + 544#64)).value) := by
  have p := h.reduced
  have c := compare_effect (runOps prefixX s) p.live p.zero
  change CheckedX s (runOps (prefixX ++ compareR) s) _
  rw [execute_append]
  refine ⟨?_,?_,c.memory.trans p.memory,c.stack.trans p.stack,c.output.trans p.output,c.live⟩
  · rw [c.flag,p.value,p.memory,p.stack]
  · rw [c.pc,p.pc,BitVec.add_assoc];rfl

end Crypto.P256.Verify.X86_64
