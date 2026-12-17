import Proofs.KzgG1Fft.X86Storage

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {s t : Cpu} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

open Crypto.Kzg.BatchInverse (write_of_perm exec_of_perm)
namespace Session
variable {w : Session} {b : Bool} {es : Events}


theorem Ready.x86 (h : w.Ready b s)
    (keep : ∀ p, ¬ (w.auth b).writable p → t.mem.read p = s.mem.read p) :
    w.Ready b t ∧ ∀ p, (view t).perm p = (view s).perm p := by
  refine ⟨⟨?_,h.rights,h.read,h.write⟩,fun _ => rfl⟩
  intro i hi
  have e := keep _ (h.rights.separate _ (h.rights.code i hi).2)
  exact (congrArg UInt8.ofBitVec e).trans (h.code i hi)

namespace Family
variable {a : Family w} {op : Site} {U : States}

def Service (a : Family w) (op : Site) : Prop :=
  ∀ {c : Cursor} {U : States}, (∀ b, w.Incoming b op c (U b)) →
    ∃ (es : Events) (T : States), 7 + es.length ≤ a.cost ∧ ∀ b, Child a b op c (U b) es (T b)

theorem pair {u v : Cpu} (le : 7 + es.length ≤ a.cost)
    (x : Child a false op c (U false) es u) (y : Child a true op c (U true) es v) :
    ∃ (es : Events) (T : States), 7 + es.length ≤ a.cost ∧ ∀ b, Child a b op c (U b) es (T b) := by
  refine ⟨es,fun b => if b then v else u,le,?_⟩
  intro b
  cases b
  · exact x
  · exact y

theorem services (target : ∀ op, canonical (receiver w.adx w.base op) = true) (k : Storage w)
    (canon : Service a .canonical) (mul : Service a .mul)
    (neg : Service a .neg) (diff : Service a .diff) (sum : Service a .sum) : Callees a := by
  refine ⟨target,Nat.le_trans (by decide : 8 ≤ 1888) k.room,?_⟩
  intro c U op
  cases op
  · exact canon
  · exact mul
  · exact neg
  · exact diff
  · exact sum

end Family
end Session

end Crypto.Kzg.G1Fft.X86_64
