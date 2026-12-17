import Proofs.KzgG1Fft.ARMStorage

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {s t : State} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

open Crypto.Kzg.BatchInverse (write_of_perm exec_of_perm)
namespace Session
variable {w : Session} {b : Bool} {es : Events}


theorem Ready.arm {I : Type} {img : I → Arm64.Program} (h : w.Ready b s)
    (run : Crypto.ARM64.Linked.LinkedExecution img s es t) :
    w.Ready b t ∧ ∀ p, (view t).perm p = (view s).perm p := by
  have perm := run.keeps_permissions
  exact ⟨⟨run.keeps_code h.code,
    fun p hp => Crypto.BlsFp2Inverse.ARM64.keeps_read run p 1 (h.read p hp),
    fun p hp => (write_of_perm perm _ _).trans (h.write p hp)⟩,perm⟩

namespace Family
variable {a : Family w} {op : Site} {U : States}

def Service (a : Family w) (op : Site) : Prop :=
  ∀ {c : Cursor} {U : States}, (∀ b, w.Incoming b op c (U b)) →
    ∃ (es : Events) (T : States), 7 + es.length ≤ a.cost ∧ ∀ b, Child a b op c (U b) es (T b)

theorem pair {u v : State} (le : 7 + es.length ≤ a.cost)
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

end Crypto.Kzg.G1Fft.ARM64
