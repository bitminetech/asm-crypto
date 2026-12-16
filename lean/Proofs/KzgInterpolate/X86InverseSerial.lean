import Proofs.KzgInterpolate.X86InverseCall
import Proofs.KzgBatchInverse.X86Returned
import Proofs.KzgBatchInverse.X86Header

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

namespace Crypto.Kzg.BatchInverse.X86_64.Inversion
open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess byteView)
open Crypto.Kzg.FrPow.X86_64
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (read8_of_cell)

variable {base : Val} {parent : BorrowScope}

structure Nested (c : Call base) (env : Environment parent) (tick : Nat) (es : List Event) (out : Cpu) : Prop where
  traceEq : es = trace c
  path : ∃ mid,
    Crypto.X86_64.Linked.LinkedSchedule (header base) c.child.authority env tick c.cpu
      (Inverse.prefixEvents base) mid ∧
    LinkedSchedule (Inverse.powerBase base) c.child.authority env (tick + (Inverse.prefixEvents base).length)
      mid (serialEvents c.child.cpu) out
  returns : ChildReturn c.cpu out
  platform : abiPlatform out = abiPlatform c.cpu
  cells : ∀ p, parent.protected p → out.mem.read p = (result c).mem.read p
  access : ∀ e ∈ es, CallAccess parent (ReportedAccess e.1 e.2.1 e.2.2)

private theorem widen {a : Authority} {s t : Cpu} {es : List Event} {own : BorrowScope}
    (path : Crypto.Kzg.FrPow.X86_64.LinkedReplay base (restrictAuthority own a) s es t) :
    Crypto.Kzg.FrPow.X86_64.LinkedReplay base a s es t := by
  induction path with
  | nil => exact .nil _
  | step live fetched form grants _ ih => exact .step live fetched form (widen_grant grants) ih

attribute [local irreducible] serial
theorem nested (c : Call base) (env : Environment parent) (tick : Nat)
    (grant : ScopedAuthority parent c.child.authority) :
    ∃ out, Nested c env tick (trace c) out := by
  have prefixPath := replay c
  have childPath := widen c.child.serial_trace
  obtain ⟨m,head,agree⟩ := prefixPath.scheduled env grant
    (fun _ i fit => grant.exec _ (c.codeAccess i fit).2) tick c.cpu.mem (fun _ _ => rfl)
  obtain ⟨n,tail,kept⟩ := childPath.scheduled env grant
    (fun w i fit => grant.exec _ (c.child.codeAccess w i fit).2)
    (fun i fit => grant.exec _ (c.child.productAccess i fit).2)
    (tick + (Inverse.prefixEvents base).length) m agree
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by generalize c.cpu = x; cases x; rfl
  rw [initial] at head
  have ret := returned c
  have platform : abiPlatform (result c) = abiPlatform c.cpu := by
    refine childPath.keeps_platform.trans ?_
    rw [c.childCPU]
    rfl
  refine ⟨{result c with mem := n},rfl,⟨_,head,tail⟩,
    ⟨ret.pc,ret.stack,ret.live,ret.dest,ret.source,ret.count,ret.index,ret.input,ret.output⟩,platform,kept,?_⟩
  intro e hit
  rcases List.mem_append.mp hit with a | b
  · exact prefixPath.borrowed_accesses grant e a
  · exact childPath.borrowed_accesses grant e b

theorem Nested.kept {c : Call base} {env : Environment parent} {tick : Nat} {es : List Event} {out : Cpu}
    (run : Nested c env tick es out) (p : Val) (held : parent.protected p)
    (stack : ¬(totalStack c.child.cpu).Contains p) (other : ¬Region.Contains ⟨c.cpu.regs.get .rsi,32⟩ p) :
    out.mem.read p = c.cpu.mem.read p :=
  (run.cells p held).trans (read8_of_cell _ (frame c p stack other))

end Crypto.Kzg.BatchInverse.X86_64.Inversion
