import Proofs.KzgG1Fft.RISCVEntryTrace

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)

open Crypto.X25519.Invert.RISCV64 (DataGrants)
open Crypto.ARM64.Imported (caller_region_read caller_region_contains_offset)
variable {c d : Context} {s t : CPU}

open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots frameSlot_index)
open Crypto.Poly1305.RISCV64 (frameSlotAddress savedOffset)
open Crypto.X25519.Invert.RISCV64 (dataGrants_append)



structure Answer (c : Context) (s : CPU) : Prop where
  ready : Ready c s
  regs : Registers c.req c.frame s
  pc : s.pc = c.base + 192#64
  saved : Saved c.entry s
  output : c.req.Result (view c.entry) (view s)
structure Link (c : Context) : Prop where
  aligned : c.entry.reg 1#5 &&& ~~~(1#64) = c.entry.reg 1#5

theorem Answer.returned (a : Answer c s) (k : Link c) :
    Restored c.entry (zeroed s) (exitState s) :=
  exit_effect a.saved a.ready.layout.good a.regs.stack k.aligned

theorem Answer.reads (a : Answer c s) :
    ∀ slot ∈ frameSlots, (Access.read (frameSlotAddress 320 (zeroed s) slot) .double).permitted
      (zeroed s).mem = true := by
  have b := a.ready
  have stack : (zeroed s).reg 2#5 = c.frame.low := by
    rw [zero_effect,Crypto.RISCV64.reg_put];exact a.regs.stack
  have mem : (zeroed s).mem = s.mem := by rw [zero_effect];rfl
  intro slot h
  rw [show frameSlots = (List.range 13).map frameSlot by decide +kernel] at h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  let j : Fin 13 := ⟨i,List.mem_range.mp hi⟩
  change (Access.read (frameSlotAddress 320 (zeroed s) (frameSlot j.val)) .double).permitted _ = true
  rw [frameSlotAddress,savedOffset,frameSlot_index j]
  have address : (zeroed s).reg 2#5 + BitVec.ofNat 64 (320 + 8 * j.val) =
      (c.entry.reg 2#5 - 112#64) + BitVec.ofNat 64 (8 * j.val) := by
    rw [stack,BitVec.ofNat_add]
    change c.entry.reg 2#5 - 432#64 + _ = _
    bv_omega
  rw [address,mem]
  have rd := caller_region_read _ _ (save_valid b.layout.good)
    (fun p hit => b.read p (.inr (b.saveArea p hit))) (8*j.val) 8 (by change 8*j.val+8 ≤ 112;omega)
  rw [b.layout.good.saved_eq] at rd
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  refine ⟨?_,rd⟩
  have eq := b.layout.stack
  change (c.entry.reg 2#5 - 432#64).toNat % 16 = 0 at eq
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at eq ⊢
  omega

theorem Answer.exit_path (a : Answer c s) : c.Path s (observations leave s) (exitState s) := by
  refine Crypto.RISCV64.Linked.fragment_replay (fragment c.base _ _ fragments.leaveOK) a.pc a.ready.code
    a.ready.exec ?_
  change Crypto.X25519.Invert.RISCV64.DataGrants leave s
  rw [restore_split,dataGrants_append]
  exact ⟨by rw [success_bytes];exact ⟨rfl,trivial⟩,restore_grants _ a.reads⟩

theorem exit_public (same : Public c d) (a : Answer c s) (b : Answer d t) :
    observations leave s = observations leave t ∧ (observations leave s).length ≤ 16 := by
  have pc : s.pc = t.pc := by rw [a.pc,b.pc,same.base]
  have sp : s.reg 2#5 = t.reg 2#5 := by exact a.regs.stack.trans ((congrArg Stack.low same.stack).trans b.regs.stack.symm)
  exact ⟨restore_public pc sp,by change 16 ≤ 16;decide⟩

structure Result (c : Context) (t : CPU) : Prop where
  output : c.req.Result (view c.entry) (view t)
  status : t.reg 10#5 = 0#64
  pc : t.pc = c.entry.reg 1#5
  stack : t.reg 2#5 = c.entry.reg 2#5
  saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = c.entry.reg (frameSlot i.val).register

theorem Answer.result (a : Answer c s) (k : Link c) : Result c (exitState s) := by
  have h := a.returned k
  refine ⟨?_,h.status.trans (zero_status _),h.returns,h.stack,h.saved⟩
  unfold view
  rw [h.memory]
  rw [zero_effect]
  exact a.output


#print axioms Answer.result
#print axioms Answer.exit_path
#print axioms exit_public

end Crypto.Kzg.G1Fft.RISCV64
