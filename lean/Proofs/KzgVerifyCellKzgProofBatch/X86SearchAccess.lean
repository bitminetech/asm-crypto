import Proofs.KzgVerifyCellKzgProofBatch.X86SearchContents

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search

open Blocks (Context Installed)
open EthLib.Cryptography.Kzg (KZGCommitment)
open X86
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView)
open Block (out cursor row slot)

open Crypto.X86_64 (Event DataByte)
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Native (eventsFor Rights data)

def Permitted (a : Authority) (log : List Event) : Prop :=
  ∀ e ∈ log,
    (∀ p, DataByte ⟨false,e.1,e.2.1.len⟩ p → canonical p = true ∧ a.executable p) ∧
    ∀ x ∈ e.2.2, ∀ p, DataByte x p → canonical p = true ∧
      if x.write then a.writable p else a.readable p

def Defined (ops : List Instr) := ∀ i ∈ ops, ∀ s, (data s i).isSome = true

private theorem live_before (ops : List Instr) (s : Cpu) (live : (execute ops s).ms = none) :
    s.ms = none := by
  induction ops with
  | nil => exact live
  | cons i tail ih =>
    by_contra dead
    have stop : s.stopped = true := by
      cases h : s.ms with
      | none => exact (dead h).elim
      | some _ => simp [Cpu.stopped,h]
    have step : X86.step i s = s := by rw [X86.step,if_pos stop]
    simp only [execute,List.foldl_cons,step] at live
    exact dead (ih live)

theorem rights_of_permissions {a : Authority} {s : Cpu} {ops : List Instr}
    (defined : Defined ops) (live : (execute ops s).ms = none)
    (ok : Permitted a (eventsFor ops s)) : Rights a s ops := by
  induction ops generalizing s with
  | nil => trivial
  | cons i tail ih =>
    obtain ⟨xs,eq⟩ := Option.isSome_iff_exists.mp (defined i List.mem_cons_self s)
    rw [eventsFor,eq,Option.getD_some] at ok
    refine ⟨live_before _ _ live,⟨xs,eq,ok _ List.mem_cons_self⟩,?_⟩
    exact ih (fun k hk => defined k (List.mem_cons_of_mem _ hk)) live
      (fun e he => ok e (List.mem_cons_of_mem _ he))

theorem block_defined (p : Block.Part) : Defined (Block.ops p) := by
  cases p <;> simp only [Defined,Block.ops,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq] <;> repeat' first | apply And.intro | intro s | rfl

theorem comparison_defined : Defined code := by
  simp only [Defined,code,comparison,compareStart,compareWord,compareEnd,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq]
  repeat' first | apply And.intro | intro s | rfl

#print axioms rights_of_permissions
#print axioms block_defined
#print axioms comparison_defined
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
