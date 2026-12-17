import Proofs.KzgG1Fft.RISCVStorage

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)

variable {s t : CPU} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

open Crypto.Kzg.BatchInverse (write_of_perm exec_of_perm)
namespace Session
variable {w : Session} {b : Bool} {es : Events}

theorem Ready.extended {op : Crypto.X25519.Invert.RISCV64.Op} (h : w.Ready b s)
    (g : (op.accesses s).all (Access.permitted s.mem) = true) : w.Ready b (op.step s) := by
  have perm := op.permissions s
  refine ⟨h.code.after_step (op := op) g,
    ⟨h.exec.align,(exec_of_perm perm _ _).trans h.exec.executable⟩,?_,
    fun p hp => (write_of_perm perm _ _).trans (h.write p hp)⟩
  intro p hp
  cases op with
  | core i =>
    simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one,Crypto.X25519.Invert.RISCV64.Op.step] using
      i.permitted_after s (.read p .byte) (by simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h.read p hp)
  | shiftRight => exact h.read p hp

theorem preservePoly {bytes base ops}
    (h : w.Ready b s) (path : Crypto.Poly1305.RISCV64.Replay bytes base s ops es t) :
    w.Ready b t ∧ ∀ p, (view t).perm p = (view s).perm p := by
  induction path with
  | nil => exact ⟨h,fun _ => rfl⟩
  | @step s t op ops events _ g _ ih =>
    obtain ⟨r,perm⟩ := ih (h.extended (op := .core (.core op)) g)
    exact ⟨r,fun p => (perm p).trans (op.permissions s p)⟩

namespace Family
variable {a : Family w} {op : Site} {U : States}

def Service (a : Family w) (op : Site) : Prop :=
  ∀ {c : Cursor} {U : States}, (∀ b, w.Incoming b op c (U b)) →
    ∃ (es : Events) (T : States), 7 + es.length ≤ a.cost ∧ ∀ b, Child a b op c (U b) es (T b)

theorem pair {u v : CPU} (le : 7 + es.length ≤ a.cost)
    (x : Child a false op c (U false) es u) (y : Child a true op c (U true) es v) :
    ∃ (es : Events) (T : States), 7 + es.length ≤ a.cost ∧ ∀ b, Child a b op c (U b) es (T b) := by
  refine ⟨es,fun b => if b then v else u,le,?_⟩
  intro b
  cases b
  · exact x
  · exact y

theorem services (canon : Service a .canonical) (mul : Service a .mul)
    (neg : Service a .neg) (diff : Service a .diff) (sum : Service a .sum) : Callees a := by
  constructor
  intro c U op
  cases op
  · exact canon
  · exact mul
  · exact neg
  · exact diff
  · exact sum

end Family
end Session

end Crypto.Kzg.G1Fft.RISCV64
