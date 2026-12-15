import Proofs.KzgBatchInverse.RISCVRuntime

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000


structure Public (c d : Context) : Prop where
  base : c.base = d.base
  stack : c.frame = d.frame
  req : c.req = d.req

structure Registers (c : Context) (i : Nat) (s : CPU) : Prop where
  stack : s.reg 2#5 = c.frame.low
  dest : s.reg 9#5 = c.req.dest.base
  source : s.reg 18#5 = c.req.source.base
  count : s.reg 19#5 = BitVec.ofNat 64 c.req.count
  index : s.reg 20#5 = BitVec.ofNat 64 i

structure Cursor (c : Context) (i off : Nat) (s : CPU) : Prop extends Registers c i s where
  active : Active c s
  pc : s.pc = c.base + BitVec.ofNat 64 off

structure Addressed (c : Context) (i : Nat) (s : CPU) : Prop where
  input : s.reg 21#5 = (slot c.req.source i).base
  output : s.reg 22#5 = (slot c.req.dest i).base

def engine (c : Context) : Traversal CPU (List Access) where
  request := c.req
  frame := c.frame
  mem := view
  path := c.Path
  front i := Cursor c i 74
  back i := Cursor c i 182
  append := fun p q => p.append q

variable {c d : Context} {s t : CPU} {i off : Nat} {es : List (List Access)}

theorem Active.field (a : Active c s) (path : c.Path s es t) {b : Region} {v : EthLib.Cryptography.Bls.Fr}
    (effect : FieldCall c.frame b (view s) (view t) v)
    (sub : ∀ p, b.Contains p → c.frame.area.Contains p) (apart : b.Disjoint c.frame.savedArea) : Active c t := by
  have g := a.ready.layout.good
  exact a.next path (.stack (effect.localOnly g sub)) (fun p h =>
    effect.unchanged p (fun q => g.isolated.2.2.2 p ⟨q,h⟩) (fun q => apart p ⟨q,h⟩))

theorem Cursor.ready (h : Cursor c i off s) : Ready c s := h.active.ready
theorem Cursor.layout (h : Cursor c i off s) : Layout c.req c.frame := h.ready.layout

theorem Cursor.before (h : Cursor c i off s) (hi : i < c.req.count) :
    s.reg 20#5 < s.reg 19#5 := by
  have small := h.layout.valid.small
  rw [h.index,h.count,BitVec.lt_def,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem Cursor.boundary (h : Cursor c i off s) (hi : i = c.req.count) :
    ¬ s.reg 20#5 < s.reg 19#5 := by
  rw [h.index,h.count,hi]
  exact Std.Irrefl.irrefl _

theorem Cursor.nonempty (h : Cursor c (i+1) off s) (hi : i < c.req.count) :
    s.reg 20#5 ≠ 0#64 := by
  have small := h.layout.valid.small
  rw [h.index,Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem Ready.link_aligned (h : Ready c s) (k : Site) : (link c.base k).toNat % 2 = 0 := by
  have := h.exec.align
  cases k <;> simp only [link,site,BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega

end Crypto.Kzg.BatchInverse.RISCV64
