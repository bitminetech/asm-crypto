import Proofs.BlsMillerLoop.RISCVPath
import Proofs.ModularAdd.RISCVSail

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsMillerLoop.Image (riscvInstructions)

structure Placement (start : CPU) (scope : BorrowScope) where
  held : ∀ i : Piece, ∀ j < byteLength i.bytes + 2, scope.protected (i.addr start + BitVec.ofNat 64 j)
  code : ∀ i : Piece, RAMWindow (i.addr start) (byteLength i.bytes + 2)
  packed : ∀ chunk ∈ riscvInstructions, ChunkPacked chunk
  data : ∀ p, scope.protected p → RAMWindow p 1

inductive SailPath {scope : BorrowScope} (env : MemorySchedule scope.protected) :
    Nat → Machine → CPU → Trace → Machine → CPU → Prop where
  | nil (tick : Nat) (m : Machine) (s : CPU) : SailPath env tick m s [] m s
  | wrapper {tick : Nat} {m n : Machine} {s t : CPU} {es : Trace}
      (run : SailRun env tick m s es n t) : SailPath env tick m s es n t
  | child {tick : Nat} {m n : Machine} {s t : CPU} {es : Trace}
      (run : Crypto.P256.ModAdd.RISCV64.Linked.SailRun env tick m s es n t) :
      SailPath env tick m s es n t
  | append {tick : Nat} {m n k : Machine} {s u t : CPU} {xs ys : Trace}
      (a : SailPath env tick m s xs n u) (b : SailPath env (tick + xs.length) n u ys k t) :
      SailPath env tick m s (xs ++ ys) k t

variable {start s serial t : CPU} {scope : BorrowScope} {events : Trace}

theorem Mapped.of_agreement (mapping : Mapped start s) (place : Placement start scope)
    (agreement : BorrowAgreement scope.protected s t) : Mapped start t := by
  refine ⟨?_,?_,mapping.even⟩
  · intro i j hj
    have held := place.held i j (by omega)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (agreement.memory _ held).symm)).trans
      (mapping.image i j hj)
  · intro i
    have shared (j : Nat) (hj : j < byteLength i.bytes + 2) :=
      agreement.memory _ (place.held i j hj)
    exact (canExec_cells_eq _ _ _ _ shared).symm.trans (mapping.exec i)

theorem Path.sail (call : Path start s events serial) (loaded : Mapped start s)
    (place : Placement start scope) (env : MemorySchedule scope.protected)
    (tick : Nat) (agree : BorrowAgreement scope.protected s t)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a))
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m t) :
    ∃ final out, SailPath env tick m t events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree m final ∧ BorrowAgreement scope.protected serial out := by
  induction call generalizing tick t m with
  | nil => exact ⟨m,t,.nil _ _ _,view,fun _ _ => rfl,agree⟩
  | wrapper run =>
    have actual := (loaded.of_agreement place agree).wrapper
    have held : ∀ j < byteLength riscvInstructions + 2,
        scope.protected (start.pc + BitVec.ofNat 64 j) := place.held .wrapper
    obtain ⟨out,scheduled,last⟩ := run.scheduled env tick agree
      (fun e he a ha => within_scope (rights e he a ha)) (fun j hj => held j (by omega))
    obtain ⟨final,steps,regs,sys⟩ := scheduled_transfer_preserves_system scheduled actual.loaded
      ⟨place.code .wrapper,actual.exec,place.packed⟩ held place.data rights board view
    exact ⟨final,out,.wrapper steps,regs,sys,last⟩
  | child i other run =>
    have actual := loaded.of_agreement place agree
    have checked := child_verified i other
    have code : ScheduledCode env i.bytes (i.addr start) t := by
      refine ⟨actual.image i,⟨place.code i,actual.exec i,checked.packed⟩,
        fun j hj => place.held i j (by omega),?_⟩
      intro pos cpu ready
      have cells (j : Nat) (hj : j < byteLength i.bytes + 2) :=
        env.preserves pos cpu _ (place.held i j hj)
      exact (canExec_cells_eq _ _ _ _ cells).symm.trans ready
    obtain ⟨out,scheduled,last⟩ := run.scheduled env tick agree
      (fun e he a ha => within_scope (rights e he a ha)) (fun j hj => place.held i j (by omega))
    obtain ⟨final,steps,regs,sys⟩ := scheduled.to_sail checked code place.data rights board view
    exact ⟨final,out,.child steps,regs,sys,last⟩
  | @append s u t' xs ys a b left right =>
    obtain ⟨mid,after,steps,regs,sys,matchMid⟩ := left loaded tick agree
      (fun e he => rights e (List.mem_append_left _ he)) board view
    obtain ⟨final,out,tail,last,sys',done⟩ := right (a.mapped loaded) (tick+xs.length) matchMid
      (fun e he => rights e (List.mem_append_right _ he)) (board.of_system sys) regs
    exact ⟨final,out,.append steps tail,last,sys.trans sys',done⟩

#print axioms Mapped.of_agreement
#print axioms Path.sail

end Crypto.BlsMillerLoop.RISCV64
