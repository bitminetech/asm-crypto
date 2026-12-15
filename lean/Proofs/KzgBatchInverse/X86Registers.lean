import Proofs.KzgBatchInverse.X86Runtime

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000


structure Public (c d : Context) : Prop where
  base : c.base = d.base
  stack : c.frame = d.frame
  req : c.req = d.req
  adx : c.adx = d.adx

structure Registers (c : Context) (i : Nat) (s : Cpu) : Prop where
  live : s.ms = none
  stack : s.regs.get .rsp = c.frame.low
  dest : s.regs.get .rbx = c.req.dest.base
  source : s.regs.get .rbp = c.req.source.base
  count : s.regs.get .r12 = BitVec.ofNat 64 c.req.count
  index : s.regs.get .r13 = BitVec.ofNat 64 i

structure Cursor (c : Context) (i off : Nat) (s : Cpu) : Prop extends Registers c i s where
  active : Active c s
  pc : s.rip = c.base + BitVec.ofNat 64 off

structure Addressed (c : Context) (i : Nat) (s : Cpu) : Prop where
  input : s.regs.get .r14 = (slot c.req.source i).base
  output : s.regs.get .r15 = (slot c.req.dest i).base

def engine (c : Context) : Traversal Cpu (Event) where
  request := c.req
  frame := c.frame
  mem := view
  path := c.Path
  front i := Cursor c i 67
  back i := Cursor c i 220
  append := fun p q => p.append q

variable {c d : Context} {s t : Cpu} {i off : Nat} {es : List (Event)}

theorem Active.field (a : Active c s) (path : c.Path s es t) {b : Region} {v : EthLib.Cryptography.Bls.Fr}
    (effect : FieldCall c.frame b (view s) (view t) v)
    (sub : ∀ p, b.Contains p → c.frame.area.Contains p) (apart : b.Disjoint c.frame.savedArea) : Active c t := by
  have g := a.ready.layout.good
  exact a.next path (.stack (effect.localOnly g sub)) (fun p h =>
    effect.unchanged p (fun q => g.isolated.2.2.2 p ⟨q,h⟩) (fun q => apart p ⟨q,h⟩))

theorem Cursor.ready (h : Cursor c i off s) : Ready c s := h.active.ready
theorem Cursor.layout (h : Cursor c i off s) : Layout c.req c.frame := h.ready.layout

theorem Cursor.before (h : Cursor c i off s) (hi : i < c.req.count) :
    s.regs.get .r13 < s.regs.get .r12 := by
  have small := h.layout.valid.small
  rw [h.index,h.count,BitVec.lt_def,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem Cursor.boundary (h : Cursor c i off s) (hi : i = c.req.count) :
    ¬ s.regs.get .r13 < s.regs.get .r12 := by
  rw [h.index,h.count,hi]
  exact Std.Irrefl.irrefl _

theorem Cursor.nonempty (h : Cursor c (i+1) off s) (hi : i < c.req.count) :
    s.regs.get .r13 ≠ 0#64 := by
  have small := h.layout.valid.small
  rw [h.index,Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem Ready.canonical_at (h : Ready c s) (off : Nat) (fit : off < 411) :
    canonical (c.base + BitVec.ofNat 64 off) = true := by
  have len : 411 ≤ Crypto.Keccak256.byteLength (instructions c.adx) := by cases c.adx <;> decide +kernel
  exact (h.rights.code off (lt_of_lt_of_le fit len)).1

theorem Ready.link_canonical (h : Ready c s) (k : Site) : canonical (link c.base k) = true :=
  h.canonical_at _ (by cases k <;> decide)

end Crypto.Kzg.BatchInverse.X86_64
