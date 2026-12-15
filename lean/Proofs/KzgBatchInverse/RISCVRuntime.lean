import Proofs.KzgBatchInverse.RISCVExit
import Proofs.KzgBatchInverse.RISCVReturned
import Proofs.KzgBatchInverse.RISCVTables
import Proofs.KzgBatchInverse.RISCVAdmission
import Proofs.KzgBatchInverse.RISCVFragments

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

structure Context where
  entry : CPU

namespace Context

abbrev base (c : Context) := c.entry.pc
abbrev frame (c : Context) := layoutAt c.entry
abbrev req (c : Context) := request c.entry
abbrev inv (c : Context) := receiver c.base .invert
abbrev mul (c : Context) := receiver c.base .forward
abbrev Path (c : Context) := Replay (images c.base)

theorem target (c : Context) : Multiply.address c.inv = c.mul := by
  exact Inversion.mul_base c.base

end Context

abbrev view (s : CPU) := s.mem

structure Ready (c : Context) (s : CPU) : Prop where
  layout : Layout c.req c.frame
  tables : Inversion.Constants c.frame c.inv s
  apart : Inversion.Separate c.req c.inv
  code : Loaded (images c.base) s.mem
  exec : CodeGrants Image.riscvInstructions c.base s
  invExec : CodeGrants Crypto.Kzg.FrInverse.Qualified.riscvPrefix c.inv s
  read : ∀ p, available c.req c.frame p → s.mem.canRead p 1 = true
  write : ∀ p, c.frame.area.Contains p ∨ c.req.dest.Contains p → s.mem.canWrite p 1 = true
  suffix : ∀ i : Fin 2, s.mem.read8 (Multiply.address c.inv + BitVec.ofNat 64 (byteLength riscvInstructions + i.val)) =
    riscvFetchSuffix[i.val]!.toBitVec

variable {c : Context} {s t u : CPU} {es : List (List Access)}

theorem Ready.next (h : Ready c s) (path : c.Path s es t)
    (same : Unchanged c.req c.frame (view s) (view t)) : Ready c t := by
  refine ⟨h.layout,h.tables.next h.apart path h.code rfl same,h.apart,path.keeps_code h.code,
    path.keeps_exec (r := Piece.main) h.exec,path.keeps_exec (r := Piece.inverse) h.invExec,
    fun p hp => Inversion.preserveRead path p (h.read p hp),
    fun p hp => (write_of_perm path.keeps_permissions _ _).trans (h.write p hp),?_⟩
  intro i
  have same' := same.byte (h.tables.codeValid .multiply) (h.tables.codeAway .multiply)
    h.apart.mul (byteLength riscvInstructions + i.val)
    (by change _ < byteLength riscvInstructions + 2;exact Nat.add_lt_add_left i.isLt _)
  exact same'.trans (h.suffix i)

theorem Ready.main (h : Ready c s) : Loaded (imagesAt c.entry) s.mem :=
  ⟨fun _ => h.code.bytes .main,fun _ => h.code.readOnly .main⟩

structure Active (c : Context) (s : CPU) : Prop where
  ready : Ready c s
  saved : Saved c.entry s

theorem Active.next (a : Active c s) (path : c.Path s es t)
    (unchanged : Unchanged c.req c.frame (view s) (view t))
    (saved : ∀ p, c.frame.savedArea.Contains p → (view t).cells p = (view s).cells p) :
    Active c t := ⟨a.ready.next path unchanged,fun p hp => (saved p hp).trans (a.saved p hp)⟩

theorem Active.same (a : Active c s) (path : c.Path s es t) (equal : t.mem = s.mem) :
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
    ⟨hp,a.ready.layout.good.inside (c.frame.bytes - c.frame.saved) c.frame.saved (by change 464 - 112 + 112 ≤ 464;decide) p h⟩))

end Crypto.Kzg.BatchInverse.RISCV64
