import Proofs.BlsPsi.RISCVMulPath
import Proofs.BlsPsi.RISCVWrapperSail

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (Replay SailRun)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)
open Crypto.Keccak256 (byteLength)

theorem multiply_segment_retire {base : Addr} {c : Invocation base} {s t initial : CPU}
    {events : List (List Access)} (i : Mul.Image)
    (path : Replay i.bytes ((Image.multiply i).address c.cpu base) s events t)
    (ctx : Context c s) (env : MemorySchedule (scope base c.cpu).protected) (tick : Nat)
    (agree : BorrowAgreement (scope base c.cpu).protected s initial)
    (ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine initial) :
    ∃ final out, SailRun env tick machine initial events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement (scope base c.cpu).protected t out := by
  have held (j : Nat) (fits : j < byteLength i.bytes+2) :
      (scope base c.cpu).protected (((Image.multiply i).address c.cpu base)+BitVec.ofNat 64 j) := image_held c (.multiply i) j fits
  have borrowed := path.borrowed_accesses ctx.authority
  obtain ⟨out,scheduled,related⟩ := path.scheduled env tick agree
    (fun e he a ha => within_scope (borrowed e he a ha)) (fun j h => held j (by omega))
  let mapping := ctx.mapped.sail (.multiply i)
  have code : ScheduledCode env i.bytes (((Image.multiply i).address c.cpu base)) initial := by
    refine ⟨?_,⟨mapping.window,?_,mapping.packed⟩,fun off fits => held off (by omega),?_⟩
    · intro j fits
      have same := agree.memory _ (held j (by omega))
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ same.symm)).trans (ctx.mapped.loaded (.multiply i) j fits)
    · have same (j : Nat) (fits : j < byteLength i.bytes+2) := agree.memory _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ same).symm.trans mapping.executable
    · intro pos cpu exec
      have same (j : Nat) (fits : j < byteLength i.bytes+2) := env.preserves pos cpu _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ same).symm.trans exec
  obtain ⟨m,retired,matchesOut,stable⟩ := scheduled.to_sail i.verified code ram borrowed board state
  exact ⟨m,out,retired,matchesOut,stable,related⟩

inductive MultiplySailPath {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | nil (tick : Nat) (m : Machine) (s : CPU) : MultiplySailPath env tick m s [] m s
  | segment {tick : Nat} {m mid out : Machine} {s t u : CPU} {front rest : List (List Access)} :
      SailRun env tick m s front mid t →
      MultiplySailPath env (tick+front.length) mid t rest out u →
      MultiplySailPath env tick m s (front ++ rest) out u

theorem multiply_retire {base : Addr} {c : Invocation base} {s t initial : CPU}
    {events : List (List Access)} (path : MultiplyPath c s events t)
    (env : MemorySchedule (scope base c.cpu).protected) (tick : Nat)
    (agree : BorrowAgreement (scope base c.cpu).protected s initial)
    (ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine initial) :
    ∃ final out, MultiplySailPath env tick machine initial events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement (scope base c.cpu).protected t out := by
  induction path generalizing tick machine initial with
  | nil => exact ⟨machine,initial,.nil _ _ _,state,fun _ _ => rfl,agree⟩
  | segment i ctx native _ ih =>
    obtain ⟨mid,transferred,first,middle,stable,related⟩ :=
      multiply_segment_retire i native ctx env tick agree ram board state
    obtain ⟨last,out,tail,lastState,restStable,finalRelated⟩ := ih _ related (board.of_system stable) middle
    exact ⟨last,out,.segment first tail,lastState,stable.trans restStable,finalRelated⟩

end Crypto.BlsPsi.RISCV64
