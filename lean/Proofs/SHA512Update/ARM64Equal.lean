import Proofs.SHA512Update.ARM64PublicTiming
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.SHA512Update.ARM64

open Crypto.Baseline Crypto.HMACSHA256
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Update (updateByteList ethLibChain)
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection SameCellsOn InstructionObservation observedAccessEvent)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.SHA512Blocks.ARM64.Caller (OrdinaryABI)
open Crypto.SHA512Final.ARM64 (FramedSchedule)

structure Invocation (base : Word) where
  view : Arm64.State
  message : ByteList
  extent : Nat
  caller : CallerMemory base view message extent
  rights : ScopedPermissions (updateScope base view extent) view.mem
  fit : (readInput view.mem (view.readReg64 .x0)).count.toNat + message.bytes.size < 2^64
  actual : Arm64.State
  regs : CPUProjection view = CPUProjection actual
  cells : SameCellsOn (updateScope base view extent).protected view.mem
    (Crypto.BlsFpSqrt.ARM64.Restricted.restrictMem (updateScope base view extent) actual.mem)

def Invocation.scope {base : Word} (call : Invocation base) := updateScope base call.view call.extent
def Invocation.env {base : Word} (call : Invocation base) := BorrowEnvironment call.scope (fun _ => True)

structure Result {base : Word} (call : Invocation base) (out : Arm64.State) : Prop where
  abi : OrdinaryABI call.actual out
  value : StateMatches out.mem (call.view.readReg64 .x0)
    (updateByteList (readInput call.view.mem (call.view.readReg64 .x0)) call.message call.fit).2
  ethereum : (readInput out.mem (call.view.readReg64 .x0)).chain =
    ethLibChain (readInput call.view.mem (call.view.readReg64 .x0)) call.message.bytes.data
  frame : ∀ p, call.scope.shared p → ¬ call.scope.exclusive p → out.mem.cells p = call.actual.mem.cells p

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.env
  Profile := fun _ => Unit
  scope := Invocation.scope
  accesses event := [observedAccessEvent event]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound call := 18000 * call.message.bytes.size + 18000
  scheduled := fun call env events out => ∀ fpcr, FramedSchedule env 0 ⟨call.actual, fpcr⟩ events ⟨out, fpcr⟩
  costed := fun call env _ events out units =>
    (∀ fpcr, FramedSchedule env 0 ⟨call.actual, fpcr⟩ events ⟨out, fpcr⟩) ∧ units = events.length
  samePublic := fun a b => PublicEntry a.view b.view

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency true in
private theorem complete : specification.Complete := by
  intro base call env
  let s := call.view
  let c := call.caller
  have pub : PublicEntry s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have run {out events} (path : LinkedReplay s events out)
      (bound : events.length ≤ 18000 * call.message.bytes.size + 18000)
      (abi : OrdinaryABI s out)
      (state : StateMatches out.mem (s.readReg64 .x0)
        (updateByteList (readInput s.mem (s.readReg64 .x0)) call.message call.fit).2)
      (eth : (readInput out.mem (s.readReg64 .x0)).chain =
        ethLibChain (readInput s.mem (s.readReg64 .x0)) call.message.bytes.data) :
      ∃ out events, specification.scheduled call env events out ∧ events.length ≤ specification.stepBound call ∧
        specification.result call out ∧
        ∀ e ∈ events, ∀ access ∈ specification.accesses e, CallAccess call.scope access := by
    obtain ⟨final, schedule, _, cells, matched, shared⟩ :=
      native_restricted_schedule path call.rights env 0 call.actual call.regs call.cells abi
    have copy := readInput_matches_cells s final.mem out.mem c.contextValid (fun p h => (cells p (.inl h)).symm)
    refine ⟨final, events, schedule, bound, ⟨matched, ⟨copy.chain.trans state.chain, copy.count.trans state.count,
      copy.tail.trans state.tail⟩, copy.chain.trans eth, shared⟩, ?_⟩
    intro event found access member
    exact (List.mem_singleton.mp member).symm ▸ path.borrowed_accesses call.rights event found
  have len : (messageCount s).toNat = call.message.bytes.size := c.payload_count
  by_cases empty : fill s = 0#64
  · obtain ⟨out, _, events, path, _, _, _, cost, shape⟩ := fresh_matched c c pub call.rights call.rights empty
    have legal := cost.trans (Nat.add_le_add_left (show 1000 ≤ 18000 by decide) (18000 * (messageCount call.view).toNat))
    rw [show (messageCount call.view).toNat = call.message.bytes.size from c.payload_count] at legal
    have native := (congrArg (LinkedReplay s events) shape).mp path
    by_cases short : messageCount s >>> 7 = 0#64
    · have numeric := congrArg BitVec.toNat short
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, len] at numeric
      change call.message.bytes.size / 128 = 0 at numeric
      have fillZero : (oldCount s).toNat % 128 = 0 := (fill_size s).symm.trans (congrArg BitVec.toNat empty)
      have small : (oldCount s).toNat % 128 + call.message.bytes.size < 128 := by omega
      obtain ⟨_, abi, data, eth, _⟩ := c.short_update small call.fit
      rw [freshOutput, if_pos short] at native
      exact run native legal abi data eth
    · obtain ⟨_, abi, data, eth, _⟩ := c.fresh_update call.rights empty short call.fit
      rw [freshOutput, if_neg short] at native
      exact run native legal abi data eth
  · by_cases short : (fill s).toNat + (messageCount s).toNat < 128
    · obtain ⟨events, path, _, _, _, cost⟩ := partial_matched c c pub empty short
      have small : (oldCount s).toNat % 128 + call.message.bytes.size < 128 := by
        rwa [fill_size, len] at short
      have eq : finish (afterRefill s) = shortOutput s := by
        rw [shortOutput, if_neg empty]
        exact congrArg (fun n => finish (refillRouted (described s) n)) (Nat.min_eq_left (by omega))
      obtain ⟨_, abi, data, eth, _⟩ := c.short_update small call.fit
      have fit : refillCount call.view ≤ call.message.bytes.size := (refillCount_fits call.view).trans_eq c.payload_count
      exact run ((congrArg (LinkedReplay s events) eq).mp path) (by omega) abi data eth
    · have enough := Nat.le_of_not_gt short
      by_cases aligned : (refillAlignedState s (refillCount s)).readReg64 .x20 &&& 7#64 = 0#64
      · obtain ⟨out, _, events, path, _, _, _, cost, shape⟩ :=
          aligned_matched c c pub call.rights call.rights empty enough aligned
        have native := (congrArg (LinkedReplay s events) shape).mp path
        by_cases zero : refillDirectCount s = 0#64
        · obtain ⟨_, abi, data, eth, _⟩ := c.aligned_refill_short_update call.rights empty enough aligned zero call.fit
          rw [alignedOutput, if_pos zero] at native
          exact run native cost abi data eth
        · obtain ⟨_, abi, data, eth, _⟩ := c.aligned_refill_direct_update call.rights empty enough aligned zero call.fit
          rw [alignedOutput, if_neg zero] at native
          exact run native cost abi data eth
      · obtain ⟨out, _, events, path, _, _, _, cost, shape⟩ :=
          unaligned_matched c c pub call.rights call.rights empty enough aligned
        obtain ⟨_, abi, data, eth, _⟩ := c.unaligned_refill_update call.rights empty enough aligned call.fit
        exact run ((congrArg (LinkedReplay s events) shape).mp path) cost abi data eth

private theorem timing : specification.Timing := by
  intro base a b ea eb same _
  obtain ⟨oa, ob, events, ra, rb, _, _⟩ :=
    scheduled_matched a.caller b.caller same a.rights b.rights ea eb 0 0 a.actual b.actual
      a.regs b.regs a.cells b.cells
  exact ⟨oa, ob, events, events.length, ⟨ra, rfl⟩, ⟨rb, rfl⟩⟩

namespace sha512_update

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun h => h.1)

end sha512_update

end Crypto.SHA512Update.ARM64
