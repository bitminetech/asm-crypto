import Proofs.BlsPsi.RISCVAfterAffine
import Proofs.BlsPsi.RISCVMulSail

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (Replay SailRun)

inductive Native {base : Addr} (c : Invocation base) : CPU → List (List Access) → CPU → Prop where
  | wrapper {s t : CPU} {events : List (List Access)}
      (ctx : Context c s) (exec : Replay riscvInstructions base s events t) : Native c s events t
  | affine {s : CPU} {events : List (List Access)}
      (exec : Crypto.BlsG2Affine.RISCV64.Native (affineCall c) (affineCPU c.cpu) events s) :
      Native c (affineCPU c.cpu) events s
  | negate {s t : CPU} {events : List (List Access)}
      (ctx : Context c s) (exec : Replay BlsFpNeg.StandardImage.riscvInstructions (Child.negX.base base) s events t) :
      Native c s events t
  | multiply {s t : CPU} {events : List (List Access)}
      (exec : MultiplyPath c s events t) : Native c s events t
  | append {s t u : CPU} {front tail : List (List Access)}
      (first : Native c s front t) (last : Native c t tail u) : Native c s (front ++ tail) u

inductive SailPath {P : BorrowScope} (env : MemorySchedule P.protected) (affineInverse : Addr) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | wrapper {tick : Nat} {m n : Machine} {s t : CPU} {events : List (List Access)} :
      SailRun env tick m s events n t → SailPath env affineInverse tick m s events n t
  | affine {tick : Nat} {m n : Machine} {s t : CPU} {events : List (List Access)} :
      Crypto.BlsG2Affine.RISCV64.SailPath env affineInverse tick m s events n t →
      SailPath env affineInverse tick m s events n t
  | negate {tick : Nat} {m n : Machine} {s t : CPU} {events : List (List Access)} :
      SailRun env tick m s events n t → SailPath env affineInverse tick m s events n t
  | multiply {tick : Nat} {m n : Machine} {s t : CPU} {events : List (List Access)} :
      MultiplySailPath env tick m s events n t → SailPath env affineInverse tick m s events n t
  | append {tick : Nat} {m mid n : Machine} {s t u : CPU} {front tail : List (List Access)} :
      SailPath env affineInverse tick m s front mid t →
      SailPath env affineInverse (tick+front.length) mid t tail n u →
      SailPath env affineInverse tick m s (front ++ tail) n u

theorem MultiplyPath.borrowed {base : Addr} {c : Invocation base} {s t : CPU} {events : List (List Access)}
    (native : MultiplyPath c s events t) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base c.cpu) (memoryEvent a) := by
  induction native with
  | nil => simp
  | segment _ ctx path _ ih =>
    intro e h a used
    rcases List.mem_append.mp h with first|last
    · exact path.borrowed_accesses ctx.authority e first a used
    · exact ih e last a used

theorem Native.borrowed {base : Addr} {c : Invocation base} {s t : CPU} {events : List (List Access)}
    (native : Native c s events t) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base c.cpu) (memoryEvent a) := by
  induction native with
  | wrapper ctx path => exact path.borrowed_accesses ctx.authority
  | affine exec => exact exec.borrowed
  | negate ctx path => exact path.borrowed_accesses ctx.authority
  | multiply exec => exact exec.borrowed
  | append _ _ head tail =>
    intro e h a used
    exact (List.mem_append.mp h).elim (fun h => head e h a used) (fun h => tail e h a used)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
theorem Native.retire {base : Addr} {c : Invocation base} {s t initial : CPU} {events : List (List Access)}
    (native : Native c s events t) (env : MemorySchedule (scope base c.cpu).protected)
    (tick : Nat) (agree : BorrowAgreement (scope base c.cpu).protected s initial)
    (ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine initial) :
    ∃ final out, SailPath env (affineInverseBase base c.cpu) tick machine initial events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement (scope base c.cpu).protected t out := by
  induction native generalizing tick machine initial with
  | wrapper ctx exec =>
    obtain ⟨m,out,run,ok,stable,related⟩ := wrapper_retire exec ctx env tick agree ram board state
    exact ⟨m,out,.wrapper run,ok,stable,related⟩
  | affine exec =>
    obtain ⟨m,out,run,ok,stable,related⟩ := exec.scheduled env ram tick board state agree
    rw [show Crypto.BlsG2Affine.RISCV64.inverseBase (affineCall c).cpu = _ from affine_base_agrees (affine_entry c)] at run
    exact ⟨m,out,.affine run,ok,stable,related⟩
  | negate ctx exec =>
    obtain ⟨m,out,run,ok,stable,related⟩ := negate_retire exec ctx env tick agree ram board state
    exact ⟨m,out,.negate run,ok,stable,related⟩
  | multiply exec =>
    obtain ⟨m,out,run,ok,stable,related⟩ := multiply_retire exec env tick agree ram board state
    exact ⟨m,out,.multiply run,ok,stable,related⟩
  | append _ _ first last =>
    obtain ⟨m,mid,head,midView,midStable,rel⟩ := first _ agree board state
    obtain ⟨n,out,tail,outView,outStable,finalRel⟩ := last _ rel (board.of_system midStable) midView
    exact ⟨n,out,.append head tail,outView,midStable.trans outStable,finalRel⟩

end Crypto.BlsPsi.RISCV64
