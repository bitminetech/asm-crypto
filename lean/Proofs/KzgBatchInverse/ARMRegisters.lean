import Proofs.KzgBatchInverse.ARMRuntime

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000


structure Public (c d : Context) : Prop where
  base : c.base = d.base
  stack : c.frame = d.frame
  req : c.req = d.req

structure Registers (c : Context) (i : Nat) (s : State) : Prop where
  live : s.status = .Running
  stack : s.sp = c.frame.low
  dest : s.readReg64 .x19 = c.req.dest.base
  source : s.readReg64 .x20 = c.req.source.base
  count : s.readReg64 .x21 = BitVec.ofNat 64 c.req.count
  index : s.readReg64 .x22 = BitVec.ofNat 64 i

structure Cursor (c : Context) (i off : Nat) (s : State) : Prop extends Registers c i s where
  active : Active c s
  pc : s.pc = c.base + BitVec.ofNat 64 off

structure Addressed (c : Context) (i : Nat) (s : State) : Prop where
  input : s.readReg64 .x23 = (slot c.req.source i).base
  output : s.readReg64 .x24 = (slot c.req.dest i).base

def engine (c : Context) : Traversal State (InstructionObservation) where
  request := c.req
  frame := c.frame
  mem := view
  path := c.Path
  front i := Cursor c i 76
  back i := Cursor c i 200
  append := fun p q => p.append q

variable {c d : Context} {s t : State} {i off : Nat} {es : List (InstructionObservation)}

theorem Active.field (a : Active c s) (path : c.Path s es t) {b : Region} {v : EthLib.Cryptography.Bls.Fr}
    (effect : FieldCall c.frame b (view s) (view t) v)
    (sub : ∀ p, b.Contains p → c.frame.area.Contains p) (apart : b.Disjoint c.frame.savedArea) : Active c t := by
  have g := a.ready.layout.good
  exact a.next path (.stack (effect.localOnly g sub)) (fun p h =>
    effect.unchanged p (fun q => g.isolated.2.2.2 p ⟨q,h⟩) (fun q => apart p ⟨q,h⟩))

theorem Cursor.ready (h : Cursor c i off s) : Ready c s := h.active.ready
theorem Cursor.layout (h : Cursor c i off s) : Layout c.req c.frame := h.ready.layout

theorem Cursor.before (h : Cursor c i off s) (hi : i < c.req.count) :
    s.readReg64 .x22 < s.readReg64 .x21 := by
  have small := h.layout.valid.small
  rw [h.index,h.count,BitVec.lt_def,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem Cursor.boundary (h : Cursor c i off s) (hi : i = c.req.count) :
    ¬ s.readReg64 .x22 < s.readReg64 .x21 := by
  rw [h.index,h.count,hi]
  exact Std.Irrefl.irrefl _

theorem Cursor.nonempty (h : Cursor c (i+1) off s) (hi : i < c.req.count) :
    s.readReg64 .x22 ≠ 0#64 := by
  have small := h.layout.valid.small
  rw [h.index,Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem mask_of_aligned (p : Address) (aligned : p.toNat % 16 = 0) : p &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change _ &&& (2^4-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact aligned

theorem Cursor.aligned (h : Cursor c i off s) : s.spAligned = true := by
  apply beq_iff_eq.mpr
  rw [h.stack]
  exact mask_of_aligned _ h.layout.stack

theorem Ready.link_aligned (h : Ready c s) (k : Site) : (link c.base k).toNat % 4 = 0 := by
  have := h.aligned
  cases k <;> simp only [link,site,BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega

end Crypto.Kzg.BatchInverse.ARM64
