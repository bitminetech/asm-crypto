import Proofs.SHA512Update.X86PublicTiming
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.X86_64 (Event Environment byteView ReportedAccess)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Update (updateByteList ethLibChain)
open Crypto.SHA512Update.ARM64 (readInput StateMatches)
open Crypto.SHA512Block.X86_64 (updateCountWord updateLengthWord)
open Crypto.SHA512Blocks.X86_64.Caller (LinkedSchedule AuthorityFlows tailReturned)

structure Invocation (base : Val) where
  view : Cpu
  message : ByteList
  extent : Nat
  rights : Authority
  caller : CallerGrants base rights view message extent
  fit : (readInput (byteView view.mem) (view.regs.get .rdi)).count.toNat + message.bytes.size < 2^64
  memory : Mem
  agreement : KeepsBorrowed (updateScope base view extent) view.mem.read memory.read

def Invocation.scope {base : Val} (call : Invocation base) := updateScope base call.view call.extent
def Invocation.env {base : Val} (call : Invocation base) := Environment call.scope

structure Result {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  abi : CallerABI {call.view with mem := call.memory} out
  value : StateMatches (byteView out.mem) (call.view.regs.get .rdi)
    (updateByteList (readInput (byteView call.view.mem) (call.view.regs.get .rdi)) call.message call.fit).2
  ethereum : (readInput (byteView out.mem) (call.view.regs.get .rdi)).chain =
    ethLibChain (readInput (byteView call.view.mem) (call.view.regs.get .rdi)) call.message.bytes.data
  frame : ∀ p, call.scope.shared p → ¬ call.scope.exclusive p → out.mem.read p = call.memory.read p

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.env
  Profile := fun _ => Unit
  scope := Invocation.scope
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := Result
  stepBound call := 16000 * call.message.bytes.size + 15000
  scheduled := fun {base} call env events out =>
    LinkedSchedule (base - 176#64) call.rights env 0 {call.view with mem := call.memory} events out
  costed := fun {base} call env _ events out units =>
    LinkedSchedule (base - 176#64) call.rights env 0 {call.view with mem := call.memory} events out ∧ units = events.length
  samePublic := fun a b => PublicEntry a.view b.view

private theorem widen_schedule {base label : Val} {call : Invocation base}
    {env : call.env} {tick : Nat} {start out : Cpu} {events : List Event}
    (run : LinkedSchedule label (scopedAuthority base call.view call.extent call.rights) env tick start events out) :
    LinkedSchedule label call.rights env tick start events out := by
  have grants : AuthorityFlows (scopedAuthority base call.view call.extent call.rights) call.rights :=
    ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩
  induction run with
  | nil => exact .nil _ _
  | step routine fetch form permitted race _ ih => exact .step routine fetch form (grants.grants permitted) race ih

private theorem length_bounds (s : Cpu) :
    (freshBlockCount s).toNat ≤ (updateLengthWord s).toNat ∧
      (refillDirectCount s).toNat ≤ (updateLengthWord s).toNat ∧
      refillCount s ≤ (updateLengthWord s).toNat ∧ freshResidual s < 128 ∧ refillResidual s < 128 := by
  have h : refillCount s ≤ (updateLengthWord s).toNat := Nat.min_le_left _ _
  refine ⟨?_, ?_, h, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
  · unfold freshBlockCount
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_self _ _
  · have fits : refillCount s < 2^64 := h.trans_lt (updateLengthWord s).isLt
    have signed : BitVec.ofNat 64 (refillCount s) ≤ updateLengthWord s := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
      exact h
    rw [refillDirectCount, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, refillRemaining,
      BitVec.toNat_sub_of_le signed]
    exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency true in
private theorem complete : specification.Complete := by
  intro base call env
  let s := call.view
  let rights := scopedAuthority base s call.extent call.rights
  let c := call.caller.scoped
  have entry : CallerMemory ((base - 176#64) + 176#64) rights s call.message call.extent := by
    rw [BitVec.sub_add_cancel]
    exact c
  have pub : PublicEntry s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨fresh, direct, fill, residual, rest⟩ := length_bounds s
  have run {stage out events}
      (path : UpdateReplay (base - 176#64) rights s events out)
      (cost : events.length ≤ 16000 * call.message.bytes.size + 15000)
      (abi : ReturnResult s stage out)
      (value : StateMatches (byteView out.mem) (s.regs.get .rdi)
        (updateByteList (readInput (byteView s.mem) (s.regs.get .rdi)) call.message call.fit).2)
      (eth : (readInput (byteView out.mem) (s.regs.get .rdi)).chain =
        ethLibChain (readInput (byteView s.mem) (s.regs.get .rdi)) call.message.bytes.data) :
      ∃ out events, specification.scheduled call env events out ∧ events.length ≤ specification.stepBound call ∧
        specification.result call out ∧
        ∀ e ∈ events, ∀ access ∈ specification.accesses e, CallAccess call.scope access := by
    obtain ⟨final, schedule, matched, state, digest, frame⟩ :=
      c.transport_result path abi call.fit value eth env 0 call.memory call.agreement
    exact ⟨final, events, widen_schedule schedule, cost, ⟨matched, state, digest, frame⟩, fun e present access seen =>
      (List.mem_singleton.mp seen).symm ▸ path.linked.borrowed c.scopeRights e present⟩
  have len : (updateLengthWord s).toNat = call.message.bytes.size := c.payload_count
  by_cases empty : updateCountWord s &&& 127#64 = 0#64
  · by_cases short : updateLengthWord s >>> 7 = 0#64
    · obtain ⟨_, p, _, cost⟩ := fresh_short_matched entry entry pub empty short
      obtain ⟨_, abi, state, eth, _⟩ := c.fresh_short_update empty short call.fit
      exact run p (by rw [← len]; omega) abi state eth
    · obtain ⟨_, p, _, cost⟩ := fresh_direct_matched entry entry pub empty short
      obtain ⟨_, abi, state, eth, _⟩ := c.fresh_direct_update empty short call.fit
      exact run p (by rw [← len]; omega) abi state eth
  · by_cases short : fillCount s + (updateLengthWord s).toNat < 128
    · obtain ⟨_, p, _, cost⟩ := partial_refill_matched entry entry pub empty short
      obtain ⟨_, abi, state, eth, _⟩ := c.partial_refill_update empty short call.fit
      exact run p (by rw [← len]; omega) abi state eth
    · have enough := Nat.le_of_not_gt short
      by_cases aligned : ((afterSkip s).regs.get .rbp + BitVec.ofNat 64 (refillCount s)) &&& 7#64 = 0#64
      · obtain ⟨events, out, _, p, _, cost, shape⟩ := aligned_refill_matched entry entry pub empty enough aligned
        obtain ⟨_, abi, state, eth, _⟩ := c.aligned_refill_update empty enough aligned call.fit
        have eq : out = tailReturned
            (if refillDirectCount s = 0#64 then refillBlockGate s (refillCount s) else refillDirectEnd s)
            (refillResidual s) := by
          by_cases zero : refillDirectCount s = 0#64
          · simp only [if_pos zero] at shape ⊢
            exact shape.1
          · simp only [if_neg zero] at shape ⊢
            exact shape.1
        have parsed := (congrArg (UpdateReplay (base - 176#64) rights s events) eq).mp p
        exact run parsed (by rw [← len]; omega) abi state eth
      · obtain ⟨_, p, _, cost⟩ := unaligned_refill_matched entry entry pub empty enough aligned
        obtain ⟨_, abi, state, eth, _⟩ := c.unaligned_refill_update empty enough aligned call.fit
        exact run p (by rw [← len]; omega) abi state eth

private theorem timing : specification.Timing := by
  intro base a b ea eb same _
  obtain ⟨events, oa, ob, ra, rb⟩ := scheduled_matched a.caller.scoped b.caller.scoped same ea eb 0 0
    a.memory b.memory a.agreement b.agreement
  exact ⟨oa, ob, events, events.length, ⟨widen_schedule ra, rfl⟩, ⟨widen_schedule rb, rfl⟩⟩

namespace sha512_update

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun h => h.1)

end sha512_update

end Crypto.SHA512Update.X86_64
