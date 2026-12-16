import Proofs.KzgFft.RISCVExit
import Proofs.KzgBatchInverse.RISCVFinish
namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack words)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op observations scalar)
open Crypto.Kzg.BatchInverse.RISCV64 (Restored restore_public restore_grants restore_split success_bytes)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)


open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read)

variable {c d : Context} {s t : CPU}

open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots frameSlot_index)
open Crypto.Poly1305.RISCV64 (frameSlotAddress savedOffset)
open Crypto.X25519.Invert.RISCV64 (dataGrants_append)


theorem Ready.saveArea (h : Ready c s) (p : Address) (hp : c.frame.savedArea.Contains p) :
    c.frame.area.Contains p :=
  h.layout.good.inside _ _ (by simp only [Context.frame,layoutAt,Stack.bytes]; decide) p hp

structure Answer (c : Context) (s : CPU) : Prop where
  atEnd : At c s (.phase .done)
  saved : Saved c.entry s
  output : words c.req.state (view s) 0 c.req.n = c.req.answer (view c.entry)
structure Link (c : Context) : Prop where
  aligned : c.entry.reg 1#5 &&& ~~~(1#64) = c.entry.reg 1#5

theorem Answer.returned (a : Answer c s) (k : Link c) :
    Restored c.entry (zeroed s) (exitState s) :=
  exit_effect a.saved a.atEnd.running.active.ready.layout.good a.atEnd.running.regs.stack k.aligned

theorem Answer.reads (a : Answer c s) :
    ∀ slot ∈ frameSlots, (Access.read (frameSlotAddress 64 (zeroed s) slot) .double).permitted
      (zeroed s).mem = true := by
  have b := a.atEnd.running.active.ready
  have stack : (zeroed s).reg 2#5 = c.frame.low := by
    rw [zero_effect,Crypto.RISCV64.reg_put];exact a.atEnd.running.regs.stack
  have mem : (zeroed s).mem = s.mem := by rw [zero_effect];rfl
  intro slot h
  rw [show frameSlots = (List.range 13).map frameSlot by decide +kernel] at h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  let j : Fin 13 := ⟨i,List.mem_range.mp hi⟩
  change (Access.read (frameSlotAddress 64 (zeroed s) (frameSlot j.val)) .double).permitted _ = true
  rw [frameSlotAddress,savedOffset,frameSlot_index j]
  have address : (zeroed s).reg 2#5 + BitVec.ofNat 64 (64 + 8 * j.val) =
      (c.entry.reg 2#5 - 112#64) + BitVec.ofNat 64 (8 * j.val) := by
    rw [stack,BitVec.ofNat_add]
    change c.entry.reg 2#5 - 176#64 + _ = _
    bv_omega
  rw [address,mem]
  have rd := caller_region_read _ _ (save_valid b.layout.good)
    (fun p hit => b.read p (.inr (b.saveArea p hit))) (8*j.val) 8 (by change 8*j.val+8 ≤ 112;omega)
  rw [b.layout.good.saved_eq] at rd
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  refine ⟨?_,rd⟩
  have eq := b.layout.stack
  change (c.entry.reg 2#5 - 176#64).toNat % 16 = 0 at eq
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at eq ⊢
  omega

theorem Answer.exit_path (a : Answer c s) : c.Path s (observations leave s) (exitState s) := by
  refine Linked.fragment_replay (main_checked c.base fragments.leaveOK) a.atEnd.pc a.atEnd.running.active.ready.code
    a.atEnd.running.active.ready.exec ?_
  change Crypto.X25519.Invert.RISCV64.DataGrants BatchInverse.RISCV64.restore s
  rw [restore_split,dataGrants_append]
  exact ⟨by rw [success_bytes];exact ⟨rfl,trivial⟩,restore_grants _ a.reads⟩

theorem exit_public (same : Public c d) (a : Answer c s) (b : Answer d t) :
    observations leave s = observations leave t ∧ (observations leave s).length ≤ 16 := by
  have pc : s.pc = t.pc := by rw [a.atEnd.pc,b.atEnd.pc,same.base]
  have sp : s.reg 2#5 = t.reg 2#5 := by exact a.atEnd.running.regs.stack.trans ((congrArg Stack.low same.stack).trans b.atEnd.running.regs.stack.symm)
  exact ⟨restore_public pc sp,by change 16 ≤ 16;decide⟩

structure Result (c : Context) (t : CPU) : Prop where
  output : words c.req.state (view t) 0 c.req.n = c.req.answer (view c.entry)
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
end Crypto.Kzg.Fft.RISCV64
