import Proofs.Ed25519Verify.RISCV64Caller
import Proofs.Ed25519Verify.RISCV64ScalarReplay

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.RISCV64.SailPort hiding scalar
open Crypto.Poly1305.RISCV64 (Op execute dataEvents)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace observePolyCode)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment Run)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell allPerm_true_iff)
open Crypto.BlsFpSqrt.ARM64.Restricted (view restricted_scope restricted_read8 restricted_exec)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_mem)

structure Progress (scope : BorrowScope) (env : Environment scope) (tick : Nat)
    (initial : Machine) (root : CPU) (events : List (List Access)) (now : Machine) (s : CPU) : Prop where
  ran : Run env tick initial root events now s
  state : StateAgrees now s
  system : SystemRegistersAgree initial now
  access : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a)

theorem Progress.append {scope env tick initial root events now s tail next out}
    (a : Progress scope env tick initial root events now s)
    (b : Progress scope env (tick + events.length) now s tail next out) :
    Progress scope env tick initial root (events ++ tail) next out :=
  ⟨a.ran.append b.ran, b.state, a.system.trans b.system, fun _ seen => (List.mem_append.mp seen).elim
    (fun h => a.access _ h) (fun h => b.access _ h)⟩

theorem text_after {image : List (Array UInt8)} {base : Addr} {extent : Nat}
    {scope env tick m s events next out}
    (path : Progress scope env tick m s events next out)
    (t : CallerText image base extent s) (held : ∀ i < extent, scope.protected (base + BitVec.ofNat 64 i))
    (readonly : ∀ i < extent, ¬scope.exclusive (base + BitVec.ofNat 64 i)) :
    CallerText image base extent out := by
  have noWrite (i : Nat) (fit : i < extent) (e : List Access) (seen : e ∈ events)
      (a : Access) (member : a ∈ e) :
      ¬(memoryEvent a).writes (base + BitVec.ofNat 64 i) := by
    intro writes
    exact readonly i fit ((path.access e seen a member).2.1 _ writes)
  refine ⟨?_, t.ram, ?_, t.length⟩
  · intro i hi
    have fit := lt_of_lt_of_le hi t.length
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (path.ran.keepsCell (held i fit)
      (fun e he a ha => noWrite i fit e he a ha)))).trans (t.loaded i hi)
  · apply (allPerm_true_iff _ _ _ _).mpr
    intro i hi
    have same : out.mem.perm (base + BitVec.ofNat 64 i) = s.mem.perm (base + BitVec.ofNat 64 i) :=
      Crypto.Ed25519.PublicKey.RISCV64.Qualified.Run.keepsPermissions path.ran (held i hi)
    rw [same]
    exact (allPerm_true_iff _ _ _ _).mp t.exec i hi

theorem clipText {image : List (Array UInt8)} {base : Addr} {extent : Nat}
    {scope : BorrowScope} {s : CPU}
    (t : CallerText image base extent s) (held : ∀ i < extent, scope.protected (base + BitVec.ofNat 64 i)) :
    CallerText image base extent (view scope s) :=
  ⟨fun i hi => by simpa only [view_mem, restricted_read8] using t.loaded i hi,
    t.ram, (restricted_exec held).trans t.exec, t.length⟩

end Crypto.Ed25519.Verify.RISCV64
