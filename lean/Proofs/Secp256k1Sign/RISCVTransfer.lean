import Proofs.Secp256k1Sign.RISCVTextLayout

namespace Crypto.Secp256k1.Sign.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.RISCV64
open Crypto.Keccak256 (byteLength)
open PointAdd.RISCV64 (fieldImage)
set_option maxRecDepth 26000
set_option maxHeartbeats 3600000

open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.ARM64.Imported (canExec_cells_eq)

structure SailCall (base : Addr) extends Call base where
  machine : Machine
  board : ScalarBoard machine
  original : StateAgrees machine cpu
  layout : TextLayout base cpu
  ram : ∀ p, (borrowScope base cpu).protected p → RAMWindow p 1

variable {base : Addr}

structure Schedule (scope : BorrowScope) where
  schedule : MemorySchedule scope.protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess scope (event tick state)

abbrev SailCall.Environment (c : SailCall base) := Schedule (borrowScope base c.cpu)

def SailCall.SailExecution (c : SailCall base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final, SailPath base env.schedule 0 c.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree c.machine final

theorem Interleaved.transfer {initial : CPU} {env : MemorySchedule (borrowScope base initial).protected}
    {k s ev t} (p : Interleaved base env k s ev t)
    (layout : TextLayout base s)
    (ram : ∀ p, (borrowScope base initial).protected p → RAMWindow p 1)
    (safe : ∀ e ∈ ev, ∀ a ∈ e, CallAccess (borrowScope base initial) (memoryEvent a))
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ f, SailPath base env k m s ev f t ∧ StateAgrees f t ∧ SystemRegistersAgree m f := by
  have held (p) (hp : linkedText base p) : (borrowScope base initial).protected p := .inl (.inl hp)
  induction p generalizing m with
  | empty => exact ⟨m,.nil,view,fun _ _ => rfl⟩
  | parent run =>
    obtain ⟨f,path,agree,stable⟩ := scheduled_transfer_preserves_system run
      layout.loaded.parent layout.parent
      (fun r j h => held _ (.inr (.inr (.inl ⟨r,j,h,rfl⟩)))) ram safe board view
    exact ⟨f,by simpa only [List.append_nil] using SailPath.scalar (base := base) path .nil,agree,stable⟩
  | product run =>
    obtain ⟨f,path,agree,stable⟩ := PointMul.RISCV64.scheduled_transfer_preserves_system run
      layout.loaded.product layout.product
      (fun r j h => held _ (.inr (.inr (.inr (.inl ⟨r,j,h,rfl⟩))))) ram safe board view
    exact ⟨f,by simpa only [List.append_nil] using SailPath.product (base := base) path .nil,agree,stable⟩
  | inverse run =>
    obtain ⟨f,path,agree,stable⟩ := PointAffine.RISCV64.scheduled_transfer_preserves_system run
      layout.loaded.inverse layout.inverse
      (fun r j h => held _ (.inr (.inr (.inr (.inr (.inl ⟨r,j,h,rfl⟩)))))) ram safe board view
    exact ⟨f,by simpa only [List.append_nil] using SailPath.scalar (base := base) path .nil,agree,stable⟩
  | @field j k s ev t active run =>
    obtain ⟨code,place⟩ := layout.field j active
    have hold (i) (h : i < byteLength (fieldImage (fieldKind j)) + 2) :=
      held (fieldAddr base j + BitVec.ofNat 64 i) (.inr (.inr (.inr (.inr (.inr ⟨j,active,i,h,rfl⟩)))))
    have image : ScheduledCode env (fieldImage (fieldKind j)) (fieldAddr base j) s :=
      ⟨code,place,fun i h => hold i (by omega),fun tick cpu exec =>
        (canExec_cells_eq _ _ _ _ (fun i h => env.preserves tick cpu _ (hold i h))).symm.trans exec⟩
    obtain ⟨f,path,agree,stable⟩ := run.to_sail
      (PointAdd.RISCV64.Routine.field (fieldKind j)).verified image ram safe board view
    exact ⟨f,by simpa only [List.append_nil] using SailPath.field (base := base) path .nil,agree,stable⟩
  | digest fetches run =>
    have placed := run.entry_placed board layout.digest layout.window
      (fun p hp => held p (.inl (.inl hp))) (fun p hp => held p (.inr (.inl hp))) ram safe fetches
    obtain ⟨f,path,agree,stable⟩ := placed.observed board (fun _ _ => rfl) view
    exact ⟨f,by simpa only [List.append_nil] using SailPath.digest (base := base) path .nil,agree,stable⟩
  | join left right a b =>
    obtain ⟨u,first,agree,stable⟩ := a layout
      (fun e h => safe e (List.mem_append_left _ h)) board view
    obtain ⟨v,second,after,sys⟩ := b (layout.after left.keeps_text)
      (fun e h => safe e (List.mem_append_right _ h)) (board.of_system stable) agree
    exact ⟨v,first.append second,after,stable.trans sys⟩

theorem SailCall.to_sail (c : SailCall base) (env : c.Environment) {ev t}
    (p : Interleaved base env.schedule 0 c.cpu ev t)
    (safe : ∀ e ∈ ev, ∀ a ∈ e, CallAccess (borrowScope base c.cpu) (memoryEvent a)) :
    c.SailExecution env ev t :=
  p.transfer c.layout c.ram safe c.board c.original

end Crypto.Secp256k1.Sign.RISCV64
