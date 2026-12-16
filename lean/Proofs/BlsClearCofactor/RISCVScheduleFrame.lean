import Proofs.BlsClearCofactor.RISCVPublic
import Proofs.BlsG2Affine.RISCVNative
import Proofs.BlsFp6Mul.RISCVViewReplay

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsClearCofactor.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsClearCofactorImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)

open Crypto.RISCV64 (MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)

variable {scope : BorrowScope} {p : Addr} {P : Addr → Prop}
  {env : MemorySchedule P} {tick : Nat} {m m' : Machine}
  {s t : CPU} {e f : Trace} {base : Addr}

def Permits (scope : BorrowScope) (e : Trace) :=
  ∀ row ∈ e, ∀ a ∈ row, CallAccess scope (memoryEvent a)

theorem Permits.left (h : Permits scope (e ++ f)) : Permits scope e :=
  fun _ x => h _ (List.mem_append_left _ x)

theorem Permits.right (h : Permits scope (e ++ f)) : Permits scope f :=
  fun _ x => h _ (List.mem_append_right _ x)

/-- A child schedule may change unowned memory between instructions. This
    records a single byte also protected by the enclosing schedule. -/
def Fixed (env : MemorySchedule P) (p : Addr) :=
  ∀ i s, (env.advance i s).cells p = s.mem.cells p

theorem schedule_byte {α : Type} {proj : Nat × LeanRV64D.instruction → Option α}
    {width : α → Nat} {step : α → CPU → CPU} {accesses : α → CPU → List Access}
    (run : OpSchedule proj width step accesses env tick m s e m' t)
    (rights : Permits scope e) (fixed : Fixed env p) (away : ¬scope.exclusive p)
    (store : ∀ (x : CPU) (o : α), (∀ a ∈ accesses o x, CallAccess scope (memoryEvent a)) →
      (step o x).mem.cells p = x.mem.cells p) :
    t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @cons i _ _ _ x _ o _ events _ _ _ _ ih =>
    have later : Permits scope events := fun row hr => rights row (List.mem_cons_of_mem _ hr)
    exact (ih later).trans ((store (x.write (env.advance i x)) o
      (rights _ (List.mem_cons_self ..))).trans (fixed i x))

theorem aes_byte (run : SailRun env tick m s e m' t) (rights : Permits scope e)
    (fixed : Fixed env p) (away : ¬scope.exclusive p) : t.mem.cells p = s.mem.cells p :=
  schedule_byte run rights fixed away (fun x o h => BlsFp6Mul.RISCV64.op_frame scope x o h p away)

open Crypto.BlsFpPow.RISCV64.Standard (ProductSail WrapperSail)
theorem product_byte (run : ProductSail env tick m s e m' t) (rights : Permits scope e)
    (fixed : Fixed env p) (away : ¬scope.exclusive p) : t.mem.cells p = s.mem.cells p :=
  schedule_byte run rights fixed away (fun x o h => BlsFp6Mul.RISCV64.op_frame scope x (.core o) h p away)

theorem wrapper_byte (run : WrapperSail env tick m s e m' t) (rights : Permits scope e)
    (fixed : Fixed env p) (away : ¬scope.exclusive p) : t.mem.cells p = s.mem.cells p := by
  refine schedule_byte run rights fixed away ?_
  intro x o h
  cases o with
  | core o => exact BlsFp6Mul.RISCV64.op_frame scope x (.core o) h p away
  | shiftNibble => rfl
  | branchSigned => simp only [BlsFpPow.RISCV64.Op.step];split <;> rfl

theorem power_byte (run : BlsFpPow.RISCV64.Standard.SailPath env tick m s e m' t)
    (rights : Permits scope e) (fixed : Fixed env p) (away : ¬scope.exclusive p) :
    t.mem.cells p = s.mem.cells p := by
  induction run with
  | done => rfl
  | wrapper a _ ih => exact (ih rights.right).trans (wrapper_byte a rights.left fixed away)
  | product a _ ih => exact (ih rights.right).trans (product_byte a rights.left fixed away)

variable {sc : BorrowScope} {sched : MemorySchedule sc.protected}

theorem inverse_byte (run : BlsFpInverse.RISCV64.Standard.EnclosingSail sched base tick m s e m' t)
    (rights : Permits scope e) (fixed : Fixed sched p) (away : ¬scope.exclusive p) :
    t.mem.cells p = s.mem.cells p := by
  obtain ⟨front,middle,back,_,_,_,before,entered,after,rfl,a,_,rfl,b,d⟩ := run
  refine (product_byte d rights.right.right.right fixed away).trans ?_
  refine (power_byte b rights.right.right.left fixed away).trans ?_
  exact (fixed _ before).trans (product_byte a rights.left fixed away)

theorem fp2_byte (run : BlsFp2Inverse.RISCV64.SailPath sched base tick m s e m' t)
    (rights : Permits scope e) (fixed : Fixed sched p) (away : ¬scope.exclusive p) :
    t.mem.cells p = s.mem.cells p := by
  induction run with
  | empty => rfl
  | segment h => exact aes_byte h rights fixed away
  | inverse h => exact inverse_byte h rights fixed away
  | append _ _ a b => exact (b rights.right).trans (a rights.left)

theorem affine_byte (run : BlsG2Affine.RISCV64.SailPath sched base tick m s e m' t)
    (rights : Permits scope e) (fixed : Fixed sched p) (away : ¬scope.exclusive p) :
    t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | segment h => exact aes_byte h rights fixed away
  | inverse h => exact fp2_byte h rights fixed away
  | append _ _ a b => exact (b rights.right).trans (a rights.left)

#print axioms affine_byte
end Crypto.BlsClearCofactor.RISCV64
