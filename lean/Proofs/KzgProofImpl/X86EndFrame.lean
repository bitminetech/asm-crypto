import Proofs.KzgProofImpl.X86LinearProgress
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.ProofImpl.X86_64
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

open EthLib.Cryptography.Kzg (TrustedSetup)
variable {st st' : TrustedSetup}
structure Answer (c : Context) (st : TrustedSetup) (s : Cpu) : Prop where
  ready : Ready c s
  live : Live s
  stack : s.regs.get .rsp = c.frame.low
  pc : s.rip = c.base + 418#64
  saved : Saved c.entry s
  output : c.req.Result st (view c.entry) (view s)
  intact : s.mem.readSize .q (c.entry.regs.get .rsp) =
    c.entry.mem.readSize .q (c.entry.regs.get .rsp)
structure Link (c : Context) : Prop where
  canonicalPC : canonical (c.entry.mem.readSize .q (c.entry.regs.get .rsp)) = true
  read : ReadWord c.auth (c.entry.regs.get .rsp)
  frozen : ∀ i < 8, ¬ c.auth.writable (c.entry.regs.get .rsp + BitVec.ofNat 64 i)

variable {es : List Event}

theorem Answer.returned (a : Answer c st s) (k : Link c) :
    RestoredFrame c.entry s (exitState s) := by
  exact exit_effect a.saved a.ready.layout.good a.stack a.live k.canonicalPC a.intact

theorem Answer.reads (a : Answer c st s) (k : Link c) :
    ∀ i < 56, canonical (s.regs.get .rsp+8#64+BitVec.ofNat 64 i) = true ∧
      c.auth.readable (s.regs.get .rsp+8#64+BitVec.ofNat 64 i) := by
  intro i hi
  have h := a.ready
  have anchor : s.regs.get .rsp+8#64 = c.entry.regs.get .rsp - 48#64 := by
    rw [a.stack]
    change c.entry.regs.get .rsp - 56#64 + 8#64 = _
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

theorem Answer.exit_path (a : Answer c st s) (k : Link c) :
    c.Path s (parentTrace leave s) (exitState s) := by
  refine Walk.main (fragment_replay (fragments c.adx).leaveOK a.pc a.ready.code
    a.ready.rights ?_ (a.returned k).live)
  exact restore_data _ _ a.live (a.reads k)

theorem exit_public (same : Public c d) (a : Answer c st s) (b : Answer d st' t) :
    parentTrace leave s = parentTrace leave t ∧ (parentTrace leave s).length ≤ 16 := by
  have pc : s.rip = t.rip := by rw [a.pc,b.pc,same.base]
  have sp : s.regs.get .rsp = t.regs.get .rsp := by exact a.stack.trans ((congrArg Stack.low same.stack).trans b.stack.symm)
  constructor
  · exact restore_public s t a.live b.live pc sp
  · rw [Crypto.BlsG1Mul.Standard.X86_64.parent_trace_length];decide +kernel


theorem Link.intact (k : Link c) (h : Ready c s)
    (unchanged : Unchanged c.req c.frame (view c.entry) (view s)) :
    s.mem.readSize .q (c.entry.regs.get .rsp) = c.entry.mem.readSize .q (c.entry.regs.get .rsp) := by
  rw [byteView_read64,byteView_read64]
  apply read64_eq_of_cells
  intro i
  have off (hit : c.frame.area.Contains (c.entry.regs.get .rsp + BitVec.ofNat 64 i.val) ∨
      c.req.writable (c.entry.regs.get .rsp + BitVec.ofNat 64 i.val)) :=
    k.frozen i i.isLt (h.write _ hit).2
  exact unchanged _ (fun x => off (.inl x)) (fun x => off (.inr x))

structure Result (c : Context) (st : TrustedSetup) (t : Cpu) : Prop where
  output : c.req.Result st (view c.entry) (view t)
  pc : t.rip = c.entry.mem.readSize .q (c.entry.regs.get .rsp)
  stack : t.regs.get .rsp = c.entry.regs.get .rsp+8#64
  live : t.ms = none
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = c.entry.regs.get (savedReg i)


theorem Answer.memory (a : Answer c st s) (k : Link c) :
    view (exitState s) = view s := by
  have h := a.returned k
  unfold view;rw [h.memory]

theorem Answer.result (a : Answer c st s) (k : Link c) : Result c st (exitState s) := by
  have h := a.returned k
  refine ⟨?_,h.pc,h.stack,h.live,h.saved⟩
  rw [a.memory k];exact a.output

#print axioms Answer.result

end Crypto.Kzg.ProofImpl.X86_64
