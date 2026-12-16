import Proofs.KzgQuotientInDomain.RISCVExit
import Proofs.KzgQuotientInDomain.RISCVTables
import Proofs.KzgQuotientInDomain.RISCVRegisters
import Proofs.KzgQuotientInDomain.RISCVCopy
import Proofs.KzgQuotientInDomain.RISCVClear
import Proofs.KzgBatchInverse.RISCVRuntime

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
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
abbrev child (c : Context) := batch c.base
abbrev count (c : Context) := c.base + BitVec.ofInt 64 Image.riscvCountDelta
abbrev inv (c : Context) := BatchInverse.RISCV64.receiver c.child .invert
abbrev mul (c : Context) := receiver c.base .mul
abbrev add (c : Context) := receiver c.base .add
abbrev sub (c : Context) := receiver c.base .sub
abbrev Path (c : Context) := Replay (images c.base)

theorem target (c : Context) : BatchInverse.RISCV64.Multiply.address c.inv = c.mul :=
  (BatchInverse.RISCV64.Context.target ⟨{c.entry with pc := c.child}⟩).trans
    (mul_base c.base)

end Context

abbrev view (s : CPU) := s.mem

structure Fixed (c : Context) (a : Region) : Prop where
  valid : a.Valid
  away : c.frame.area.Disjoint a
  frozen : Frozen c.req a

def addRegion (c : Context) : Region := ⟨c.add,byteLength FrAdd.riscvInstructions + 2⟩
def subRegion (c : Context) : Region := ⟨c.sub,byteLength FrSub.riscvInstructions + 2⟩

structure Ready (c : Context) (s : CPU) : Prop where
  layout : Layout c.req c.frame
  tables : BatchInverse.RISCV64.Inversion.Constants c.frame c.inv s
  apart : Inversion.Separate c.req c.inv
  code : Loaded (images c.base) s.mem
  exec : CodeGrants Image.riscvInstructions c.base s
  invExec : CodeGrants Crypto.Kzg.FrInverse.Qualified.riscvPrefix c.inv s
  read : ∀ p, available c.req c.frame p → s.mem.canRead p 1 = true
  write : ∀ p, c.frame.area.Contains p ∨ c.req.writable p → s.mem.canWrite p 1 = true
  suffix : ∀ i : Fin 2, s.mem.read8 (BatchInverse.RISCV64.Multiply.address c.inv + BitVec.ofNat 64 (byteLength riscvInstructions + i.val)) =
    riscvFetchSuffix[i.val]!.toBitVec
  size : Literal c.req c.frame c.count
  countValue : (view s).read64 c.count = 4096#64
  addition : Fixed c (addRegion c)
  subtraction : Fixed c (subRegion c)
  countRead : ∀ p, (Region.mk c.count 8).Contains p → s.mem.canRead p 1 = true
  addExec : s.mem.canExec c.add (addRegion c).bytes = true
  addSuffix : ∀ i : Fin 2, s.mem.read8 (c.add + BitVec.ofNat 64 (byteLength FrAdd.riscvInstructions + i.val)) =
    FrAdd.riscvFetchSuffix[i.val]!.toBitVec
  subExec : s.mem.canExec c.sub (subRegion c).bytes = true
  subSuffix : ∀ i : Fin 2, s.mem.read8 (c.sub + BitVec.ofNat 64 (byteLength FrSub.riscvInstructions + i.val)) =
    FrSub.riscvFetchSuffix[i.val]!.toBitVec
  batchExec : CodeGrants BatchInverse.Image.riscvInstructions c.child s

variable {c : Context} {s t u : CPU} {es : List (List Access)}

theorem Ready.transport (h : Ready c s) (perm : ∀ p, t.mem.perm p = s.mem.perm p)
    (read : ∀ p, s.mem.canRead p 1 = true → t.mem.canRead p 1 = true)
    (loaded : Loaded (images c.base) t.mem)
    (same : Unchanged c.req c.frame (view s) (view t)) : Ready c t := by
  have count := (h.size.stable same).trans h.countValue
  refine ⟨h.layout,Inversion.advance h.tables h.apart perm read loaded rfl same,h.apart,loaded,
    ⟨h.exec.align,(exec_of_perm perm _ _).trans h.exec.executable⟩,⟨h.invExec.align,(exec_of_perm perm _ _).trans h.invExec.executable⟩,
    fun p hp => read p (h.read p hp),
    fun p hp => (write_of_perm perm _ _).trans (h.write p hp),?_,
    h.size,count,h.addition,h.subtraction,fun p hp => read p (h.countRead p hp),
    (exec_of_perm perm _ _).trans h.addExec,?_,
    (exec_of_perm perm _ _).trans h.subExec,?_,
    ⟨h.batchExec.align,(exec_of_perm perm _ _).trans h.batchExec.executable⟩⟩
  · intro i
    have same' := same.byte (h.tables.codeValid .multiply) (h.tables.codeAway .multiply)
      h.apart.mul (byteLength riscvInstructions + i.val)
      (by change _ < byteLength riscvInstructions + 2;exact Nat.add_lt_add_left i.isLt _)
    exact same'.trans (h.suffix i)
  · intro i
    exact (same.byte h.addition.valid h.addition.away h.addition.frozen
      (byteLength FrAdd.riscvInstructions + i.val) (Nat.add_lt_add_left i.isLt _)).trans (h.addSuffix i)
  · intro i
    exact (same.byte h.subtraction.valid h.subtraction.away h.subtraction.frozen
      (byteLength FrSub.riscvInstructions + i.val) (Nat.add_lt_add_left i.isLt _)).trans (h.subSuffix i)

theorem Ready.next (h : Ready c s) (path : c.Path s es t)
    (same : Unchanged c.req c.frame (view s) (view t)) : Ready c t :=
  h.transport path.keeps_permissions (Inversion.preserveRead path) (path.keeps_code h.code) same

theorem Ready.main (h : Ready c s) : Loaded (imagesAt c.entry) s.mem :=
  ⟨fun _ => h.code.bytes .main,fun _ => h.code.readOnly .main⟩


structure Active (c : Context) (s : CPU) : Prop where
  ready : Ready c s
  saved : Saved c.entry s

theorem Active.step (a : Active c s) (path : c.Path s es t)
    (same : Preserved c.req c.frame (view s) (view t)) : Active c t :=
  ⟨a.ready.next path same.frame,fun p hp => (same.saved p hp).trans (a.saved p hp)⟩

theorem Active.same (a : Active c s) (path : c.Path s es t) (equal : t.mem = s.mem) :
    Active c t := a.step path (.same (by unfold view;rw [equal]))

theorem Active.output (a : Active c s) (path : c.Path s es t)
    (away : Outside c.req.dest (view s) (view t)) : Active c t :=
  a.step path (.result a.ready.layout away)

end Crypto.Kzg.QuotientInDomain.RISCV64
