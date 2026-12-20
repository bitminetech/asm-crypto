import Proofs.BlsFastAggregateVerifyCached.X86LocateFamily

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsXmd.X86_64 (record rd Granted)
open Crypto.ARM64.Imported (DataAccess)

def locateRows : List Instr → Cpu → List (List DataAccess)
  | [], _ => []
  | i::tail, s => locateData s i :: locateRows tail (step i s)

theorem locate_replay {fast : Bool} {base : Val} {auth : Authority} {s : Cpu}
    {off : Nat} {ops : List Instr} (check : checkedAt fast off ops = true)
    (form : ∀ i ∈ ops, LocateForm i)
    (pc : s.rip = base + BitVec.ofNat 64 off) (live : s.ms = none)
    (image : loaded (bytes fast) base s)
    (code : CodeAuthority (bytes fast) base auth)
    (perm : ∀ d ∈ (locateRows ops s).flatten, Granted auth d) :
    LinkedReplay (locateFamily fast base) auth s (record s.rip ops (locateRows ops s))
      (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [checkedAt,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨⟨parsed,size,fit⟩,rest⟩ := check
    have kind := form i List.mem_cons_self
    obtain ⟨active,next,mem,_⟩ := kind.frame s live
    have fetch := fetch_loaded image pc fit parsed
    rw [locateRows,List.flatten_cons] at perm
    rw [locateRows,record]
    refine .step (family := locateFamily fast base) (r := ()) live fetch kind rfl
      ⟨?_,fun d here => perm d (List.mem_append_left _ here)⟩ ?_
    · rintro _ ⟨j,inside,rfl⟩
      change j < i.len at inside
      rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
      exact code.code _ (by omega)
    · have keep : loaded (bytes fast) base (step i s) := by
        unfold loaded
        rw [mem]
        exact image
      rw [← next]
      rw [pc,BitVec.add_assoc,← BitVec.ofNat_add] at next
      exact ih rest (fun j hj => form _ (List.mem_cons_of_mem _ hj)) next active keep
        (fun d hd => perm _ (List.mem_append_right _ hd))

theorem address_form : ∀ i ∈ addresses, LocateForm i := by
  intro i h
  simp only [addresses,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> constructor

theorem hint_form : ∀ i ∈ hintCode, LocateForm i := by
  intro i h
  simp only [hintCode,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> constructor

#print axioms locate_replay
#print axioms address_form
#print axioms hint_form

end Crypto.BlsFastAggregateVerifyCached.X86_64
