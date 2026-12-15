import Proofs.KzgBatchInverse.X86Exit
import Proofs.KzgBatchInverse.X86Returned
import Proofs.KzgBatchInverse.X86Tables
import Proofs.KzgBatchInverse.X86Admission
import Proofs.KzgBatchInverse.X86Fragments

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

structure Context where
  entry : Cpu
  adx : Bool
  auth : Authority

namespace Context

abbrev base (c : Context) := c.entry.rip
abbrev frame (c : Context) := layoutAt c.entry
abbrev req (c : Context) := request c.entry
abbrev inv (c : Context) := receiver c.adx c.base .invert
abbrev mul (c : Context) := receiver c.adx c.base .forward
abbrev Path (c : Context) := Walk c.adx c.base c.auth

theorem target (c : Context) : Multiply.address c.inv = c.mul := by
  exact Inversion.mul_base c.adx c.base

end Context

abbrev view (s : Cpu) := byteView s.mem

structure Ready (c : Context) (s : Cpu) : Prop where
  layout : Layout c.req c.frame
  tables : Inversion.Constants c.frame c.inv c.auth s
  apart : Inversion.Separate c.req c.inv
  code : loaded (instructions c.adx) c.base s
  rights : CodeAuthority (instructions c.adx) c.base c.auth
  read : ∀ p, available c.req c.frame p → canonical p = true ∧ c.auth.readable p
  write : ∀ p, c.frame.area.Contains p ∨ c.req.dest.Contains p → canonical p = true ∧ c.auth.writable p
  pool : (Crypto.Kzg.FrMul.X86_64.poolRegion (Multiply.address c.inv)).base.toNat % 8 = 0

variable {c : Context} {s t u : Cpu} {es : List (Event)}

theorem Ready.next (h : Ready c s) (path : c.Path s es t)
    (same : Unchanged c.req c.frame (view s) (view t)) : Ready c t := by
  exact ⟨h.layout,h.tables.next h.apart path h.rights.separate same,h.apart,
    Inversion.preserveCode path h.rights.separate h.rights.code h.code,h.rights,h.read,h.write,h.pool⟩

structure Active (c : Context) (s : Cpu) : Prop where
  ready : Ready c s
  saved : Saved c.entry s

theorem Active.next (a : Active c s) (path : c.Path s es t)
    (unchanged : Unchanged c.req c.frame (view s) (view t))
    (saved : ∀ p, c.frame.savedArea.Contains p → (view t).cells p = (view s).cells p) :
    Active c t := ⟨a.ready.next path unchanged,fun p hp => (saved p hp).trans (a.saved p hp)⟩

theorem Active.same (a : Active c s) (path : c.Path s es t) (equal : byteView t.mem = byteView s.mem) :
    Active c t := by
  apply a.next path
  · intro p _ _
    unfold view
    rw [equal]
  · intro p _
    unfold view
    rw [equal]

theorem Active.stack (a : Active c s) (path : c.Path s es t) {b : Region}
    (away : Outside b (view s) (view t)) (sub : ∀ p, b.Contains p → c.frame.area.Contains p)
    (apart : b.Disjoint c.frame.savedArea) : Active c t :=
  a.next path (.stack (away.widen sub)) (fun p h => away p (fun hp => apart p ⟨hp,h⟩))

theorem Active.output (a : Active c s) (path : c.Path s es t)
    (away : Outside c.req.dest (view s) (view t)) : Active c t :=
  a.next path (.output away) (fun p h => away p (fun hp => a.ready.layout.apart.1 p
    ⟨hp,a.ready.layout.good.inside (c.frame.bytes - c.frame.saved) c.frame.saved (by change 328 - 48 + 48 ≤ 328;decide) p h⟩))

end Crypto.Kzg.BatchInverse.X86_64
