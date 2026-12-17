import Proofs.KzgFk20.RISCVEntryTrace
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)

open Crypto.X25519.Invert.RISCV64 (DataGrants)
open Crypto.ARM64.Imported (caller_region_read caller_region_contains_offset)

structure Origin where
  world : Session
  side : Bool
  entry : CPU
  initial : world.Initial side entry

abbrev Origin.base (c : Origin) := c.world.base
abbrev Origin.req (c : Origin) := c.world.req
abbrev Origin.frame (c : Origin) := layoutAt c.entry
abbrev Origin.Path (c : Origin) := c.world.Parent c.side
def Live (s : CPU) := True

variable {c d : Origin} {s t : CPU}

theorem Origin.frame_eq (c : Origin) : c.frame = c.world.frame := c.initial.frame.symm
theorem Origin.layout (c : Origin) : Layout c.req c.frame := c.initial.layout


open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots frameSlot_index)
open Crypto.Poly1305.RISCV64 (frameSlotAddress savedOffset)
open Crypto.X25519.Invert.RISCV64 (dataGrants_append)



open EthLib.Cryptography.Kzg (TrustedSetup)
variable {st st' : TrustedSetup}
open Crypto.Kzg.G1Lincomb.RISCV64 (Restored restore_grants restore_public)
structure Answer (c : Origin) (st : TrustedSetup) (s : CPU) : Prop where
  ready : c.world.Ready c.side s
  live : Live s
  stack : s.reg 2#5 = c.frame.low
  pc : s.pc = c.base + 376#64
  saved : Saved c.entry s
  output : c.req.Result st (view c.entry) (view s)
structure Link (c : Origin) : Prop where
  aligned : c.entry.reg 1#5 &&& ~~~(1#64) = c.entry.reg 1#5

theorem Answer.returned (a : Answer c st s) (k : Link c) :
    Restored c.entry s (exitState s) :=
  exit_effect a.saved c.layout.good a.stack k.aligned

theorem Answer.reads (a : Answer c st s) :
    ∀ slot ∈ frameSlots, (Access.read (frameSlotAddress 0 s slot) .double).permitted
      s.mem = true := by
  have b := a.ready
  have stack := a.stack
  intro slot h
  rw [show frameSlots = (List.range 13).map frameSlot by decide +kernel] at h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  let j : Fin 13 := ⟨i,List.mem_range.mp hi⟩
  change (Access.read (frameSlotAddress 0 s (frameSlot j.val)) .double).permitted _ = true
  rw [frameSlotAddress,savedOffset,frameSlot_index j]
  have address : s.reg 2#5 + BitVec.ofNat 64 (0 + 8 * j.val) =
      (c.entry.reg 2#5 - 112#64) + BitVec.ofNat 64 (8 * j.val) := by
    rw [stack,BitVec.ofNat_add]
    change c.entry.reg 2#5 - 112#64 + _ = _
    bv_omega
  rw [address]
  have rd := caller_region_read _ _ (save_valid c.layout.good)
    (fun p hit => b.read p (.inl (.inr (c.initial.saveArea p hit)))) (8*j.val) 8 (by change 8*j.val+8 ≤ 112;omega)
  rw [c.layout.good.saved_eq] at rd
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  refine ⟨?_,rd⟩
  have eq := c.layout.stack
  change (c.entry.reg 2#5 - 112#64).toNat % 16 = 0 at eq
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at eq ⊢
  omega

theorem Answer.exit_path (a : Answer c st s) : c.Path s (observations leave s) (exitState s) := by
  refine a.ready.path fragments.leaveOK a.pc ?_
  change Crypto.X25519.Invert.RISCV64.DataGrants leave s
  exact restore_grants _ a.reads

theorem exit_public (base : c.base = d.base) (stack : c.frame = d.frame) (a : Answer c st s) (b : Answer d st' t) :
    observations leave s = observations leave t ∧ (observations leave s).length ≤ 16 := by
  have pc : s.pc = t.pc := by rw [a.pc,b.pc,base]
  have sp : s.reg 2#5 = t.reg 2#5 := by exact a.stack.trans ((congrArg Stack.low stack).trans b.stack.symm)
  exact ⟨restore_public pc sp,by change 15 ≤ 16;decide⟩

structure Result (c : Origin) (st : TrustedSetup) (t : CPU) : Prop where
  output : c.req.Result st (view c.entry) (view t)
  pc : t.pc = c.entry.reg 1#5
  stack : t.reg 2#5 = c.entry.reg 2#5
  saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = c.entry.reg (frameSlot i.val).register


theorem Answer.memory (a : Answer c st s) (k : Link c) :
    view (exitState s) = view s := by
  have h := a.returned k
  exact h.memory

theorem Answer.result (a : Answer c st s) (k : Link c) : Result c st (exitState s) := by
  have h := a.returned k
  refine ⟨?_,h.returns,h.stack,h.saved⟩
  rw [a.memory k];exact a.output

#print axioms Answer.result

end Crypto.Kzg.Fk20.RISCV64
