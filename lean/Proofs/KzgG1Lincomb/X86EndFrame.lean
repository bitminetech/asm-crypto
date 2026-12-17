import Proofs.KzgBatchInverse.X86Finish
import Proofs.KzgG1Lincomb.X86EntryTrace

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (caller_region_read caller_region_contains_offset)
variable {c d : Context} {s t : Cpu}

open Crypto.Poly1305.X86_64 (data_grants_append)
open Crypto.X86_64 (byteView_read64 savedReg)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsG1Add.Standard.X86_64 (clearEax clear_register)

open Crypto.Kzg.BatchInverse.X86_64 (ReadWord trace_cat)

structure Answer (c : Context) (s : Cpu) : Prop where
  ready : Ready c s
  live : Live s
  stack : s.regs.get .rsp = c.frame.low
  pc : s.rip = c.base + 627#64
  saved : Saved c.entry s
  output : c.req.Result (view c.entry) (view s) (s.regs.get .rax)
  rollback : s.regs.get .rax ≠ 0 → Crypto.Kzg.BatchInverse.Outside c.frame.area (view c.entry) (view s)
  intact : s.mem.readSize .q (c.entry.regs.get .rsp) =
    c.entry.mem.readSize .q (c.entry.regs.get .rsp)
structure Link (c : Context) : Prop where
  canonicalPC : canonical (c.entry.mem.readSize .q (c.entry.regs.get .rsp)) = true
  read : ReadWord c.auth (c.entry.regs.get .rsp)
  frozen : ∀ i < 8, ¬ c.auth.writable (c.entry.regs.get .rsp + BitVec.ofNat 64 i)

variable {es : List Event}

theorem Answer.returned (a : Answer c s) (k : Link c) :
    RestoredFrame c.entry s (exitState s) := by
  exact exit_effect a.saved a.ready.layout.good a.stack a.live k.canonicalPC a.intact

theorem Answer.reads (a : Answer c s) (k : Link c) :
    ∀ i < 56, canonical (s.regs.get .rsp+40#64+BitVec.ofNat 64 i) = true ∧
      c.auth.readable (s.regs.get .rsp+40#64+BitVec.ofNat 64 i) := by
  intro i hi
  have h := a.ready
  have anchor : s.regs.get .rsp+40#64 = c.entry.regs.get .rsp - 48#64 := by
    rw [a.stack]
    change c.entry.regs.get .rsp - 88#64 + 40#64 = _
    bv_omega
  rw [anchor]
  by_cases short : i < 48
  · have z := h.read _ (.inr (h.saveArea _
      (caller_region_contains_offset _ (save_valid h.layout.good) i short)))
    rw [h.layout.good.saved_eq] at z
    exact z
  · have fit : i - 48 < 8 := by omega
    have eq : c.entry.regs.get .rsp - 48#64 + BitVec.ofNat 64 i =
        c.entry.regs.get .rsp + BitVec.ofNat 64 (i - 48) := by
      rw [show i = 48 + (i-48) by omega]
      rw [BitVec.ofNat_add,Nat.add_sub_cancel_left]
      bv_omega
    rw [eq]
    exact k.read _ fit

theorem Answer.exit_path (a : Answer c s) (k : Link c) :
    c.Path s (parentTrace leave s) (exitState s) := by
  refine (fragment_replay (fragments c.adx).leaveOK a.pc a.ready.code
    a.ready.rights ?_ (a.returned k).live)
  exact restore_data _ _ a.live (a.reads k)

theorem exit_public (same : Public c d) (a : Answer c s) (b : Answer d t) :
    parentTrace leave s = parentTrace leave t ∧ (parentTrace leave s).length ≤ 16 := by
  have pc : s.rip = t.rip := by rw [a.pc,b.pc,same.base]
  have sp : s.regs.get .rsp = t.regs.get .rsp := by exact a.stack.trans ((congrArg Stack.low same.stack).trans b.stack.symm)
  constructor
  · exact restore_public s t a.live b.live pc sp
  · rw [Crypto.BlsG1Mul.Standard.X86_64.parent_trace_length];decide +kernel

structure Result (c : Context) (t : Cpu) : Prop where
  output : c.req.Result (view c.entry) (view t) (t.regs.get .rax)
  rollback : t.regs.get .rax ≠ 0 → ∀ p, c.req.writable p → (view t).cells p = (view c.entry).cells p
  pc : t.rip = c.entry.mem.readSize .q (c.entry.regs.get .rsp)
  stack : t.regs.get .rsp = c.entry.regs.get .rsp+8#64
  live : t.ms = none
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = c.entry.regs.get (savedReg i)

theorem Answer.result (a : Answer c s) (k : Link c) : Result c (exitState s) := by
  have h := a.returned k
  refine ⟨?_,?_,h.pc,h.stack,h.live,h.saved⟩
  all_goals
    unfold view
    rw [h.memory,h.status]
    first | exact a.output | exact fun ne p hp => a.rollback ne p (a.ready.layout.apart p (.inr hp))
#print axioms Answer.result
#print axioms Answer.exit_path
#print axioms exit_public

end Crypto.Kzg.G1Lincomb.X86_64
