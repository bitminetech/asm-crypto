import Proofs.KzgBatchInverse.X86EntryTrace
import Proofs.KzgQuotientInDomain.X86Reserve

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace parent_trace_length)
open Crypto.Poly1305.X86_64 (callerEnter entered_caller_state caller_enter_execution move move_effect leaWord lea_word_effect)

theorem args_public (s t : Cpu) (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace pointers s = parentTrace pointers t := by
  have mv (u : Cpu) (r q : GPR) : Crypto.P256.PointMul.X86_64.observes u (move r q) = some [] := rfl
  have lea (u : Cpu) : Crypto.P256.PointMul.X86_64.observes u (leaWord .r15 .r14 131072#64 7) = some [] := rfl
  simp only [pointers,parentTrace,mv,lea,Option.getD_some,move_effect,lea_word_effect,ls,lt,pc]

theorem entry_public (same : Public c d) (h : Ready c c.entry) (g : Ready d d.entry)
    (ls : Live c.entry) (lt : Live d.entry) :
    entryEvents c.entry = entryEvents d.entry ∧ (entryEvents c.entry).length ≤ 24 := by
  have pc : c.entry.rip = d.entry.rip := same.base
  have sp : c.entry.regs.get .rsp = d.entry.regs.get .rsp := congrArg Stack.top same.stack
  unfold entryEvents
  constructor
  · have first : c.entry.regs.get .rsi = d.entry.regs.get .rsi := congrArg Request.poly same.req
    have eq := BatchInverse.X86_64.initial_public _ _ ls lt pc sp first
    have shape : BatchInverse.X86_64.initial = callerEnter 72#64 4 ++ BatchInverse.X86_64.enterPointers := rfl
    rw [shape,trace_cat,trace_cat] at eq
    have enter := List.append_inj_left eq (by rw [parent_trace_length,parent_trace_length])
    rw [capture_bytes,trace_cat,trace_cat,enter,
      caller_enter_execution _ _ _ ls,caller_enter_execution _ _ _ lt]
    obtain ⟨sl,scp,_,_⟩ := entered_caller_state c.entry 72#64 4
    obtain ⟨tl,tcp,_,_⟩ := entered_caller_state d.entry 72#64 4
    exact congrArg (_ ++ ·) (args_public _ _ (by rw [scp,tcp,pc]) (sl.trans ls) (tl.trans lt))
  · rw [parent_trace_length];decide +kernel

end Crypto.Kzg.QuotientInDomain.X86_64
