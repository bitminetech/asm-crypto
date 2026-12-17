import Proofs.KzgBatchInverse.X86Rights
import Proofs.KzgFk20.X86EntryTrace
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (caller_region_read caller_region_contains_offset)

structure Origin where
  world : Session
  side : Bool
  entry : Cpu
  initial : world.Initial side entry

abbrev Origin.base (c : Origin) := c.world.base
abbrev Origin.req (c : Origin) := c.world.req
abbrev Origin.frame (c : Origin) := layoutAt c.entry
abbrev Origin.Path (c : Origin) := c.world.Parent c.side
def Live (s : Cpu) := s.ms = none

variable {c d : Origin} {s t : Cpu}

theorem Origin.frame_eq (c : Origin) : c.frame = c.world.frame := c.initial.frame.symm
theorem Origin.layout (c : Origin) : Layout c.req c.frame := c.initial.layout

abbrev Origin.adx (c : Origin) := c.world.adx
abbrev Origin.auth (c : Origin) := c.world.auth c.side

theorem grants_of_standard {auth : Crypto.Baseline.Authority} {ops : List Instr}
    (h : Crypto.Poly1305.X86_64.DataGrants auth ops s) : Grants auth ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i tail ih =>
    obtain ⟨⟨events,trace,good⟩,rest⟩ := h
    refine ⟨?_,ih rest⟩
    unfold accessList
    split
    · exact ⟨[],rfl,by simp⟩
    · exact ⟨events,trace,good⟩


open Crypto.Poly1305.X86_64 (data_grants_append)
open Crypto.X86_64 (byteView_read64 savedReg)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsG1Add.Standard.X86_64 (clearEax clear_register)

open Crypto.Kzg.BatchInverse.X86_64 (ReadWord)

open EthLib.Cryptography.Kzg (TrustedSetup)
variable {st st' : TrustedSetup}
structure Answer (c : Origin) (st : TrustedSetup) (s : Cpu) : Prop where
  ready : c.world.Ready c.side s
  live : Live s
  stack : s.regs.get .rsp = c.frame.low
  pc : s.rip = c.base + 490#64
  saved : Saved c.entry s
  output : c.req.Result st (view c.entry) (view s)
  intact : s.mem.readSize .q (c.entry.regs.get .rsp) =
    c.entry.mem.readSize .q (c.entry.regs.get .rsp)
structure Link (c : Origin) : Prop where
  canonicalPC : canonical (c.entry.mem.readSize .q (c.entry.regs.get .rsp)) = true
  read : ReadWord c.auth (c.entry.regs.get .rsp)
  frozen : ∀ i < 8, ¬ c.auth.writable (c.entry.regs.get .rsp + BitVec.ofNat 64 i)

variable {es : List Event}

theorem Answer.returned (a : Answer c st s) (k : Link c) :
    RestoredFrame c.entry s (exitState s) := by
  exact exit_effect a.saved c.layout.good a.stack a.live k.canonicalPC a.intact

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
  · have z := h.read _ (.inl (.inr (c.initial.saveArea _
      (caller_region_contains_offset _ (save_valid c.layout.good) i short))))
    rw [c.layout.good.saved_eq] at z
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
  refine fragment_replay (fragments c.adx).leaveOK a.pc a.ready.code
    a.ready.rights ?_ (a.returned k).live
  exact grants_of_standard (restore_data _ _ a.live (a.reads k))

theorem exit_public (base : c.base = d.base) (stack : c.frame = d.frame) (a : Answer c st s) (b : Answer d st' t) :
    parentTrace leave s = parentTrace leave t ∧ (parentTrace leave s).length ≤ 16 := by
  have pc : s.rip = t.rip := by rw [a.pc,b.pc,base]
  have sp : s.regs.get .rsp = t.regs.get .rsp := by exact a.stack.trans ((congrArg Stack.low stack).trans b.stack.symm)
  constructor
  · exact restore_public s t a.live b.live pc sp
  · rw [Crypto.BlsG1Mul.Standard.X86_64.parent_trace_length];decide +kernel


theorem Link.intact (k : Link c) (h : c.world.Ready c.side s)
    (unchanged : Unchanged c.req c.frame (view c.entry) (view s)) :
    s.mem.readSize .q (c.entry.regs.get .rsp) = c.entry.mem.readSize .q (c.entry.regs.get .rsp) := by
  rw [byteView_read64,byteView_read64]
  apply read64_eq_of_cells
  intro i
  have off (hit : c.frame.area.Contains (c.entry.regs.get .rsp + BitVec.ofNat 64 i.val) ∨
      c.req.writable (c.entry.regs.get .rsp + BitVec.ofNat 64 i.val)) :=
    k.frozen i i.isLt (h.write _ (hit.elim (fun h => .inr (c.frame_eq ▸ h)) Or.inl)).2
  exact unchanged _ (fun x => off (.inl x)) (fun x => off (.inr x))

structure Result (c : Origin) (st : TrustedSetup) (t : Cpu) : Prop where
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

end Crypto.Kzg.Fk20.X86_64
