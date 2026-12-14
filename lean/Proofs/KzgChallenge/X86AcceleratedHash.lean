import Proofs.KzgChallenge.X86Hash
import Proofs.X86_64.SHAConfidentiality
import Proofs.HMACSHA256.X86AcceleratedKeySchedule

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace Crypto.Kzg.Challenge.X86_64.Accelerated

open X86 Crypto.Baseline Crypto.X86_64.SHA
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (byteView)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.HMACSHA256.X86_64 (acceleratedSHAEnvironment)
open EthLib.Cryptography.Kzg (Blob Bytes48)

variable {base : Val} {s t out other : Cpu} {blob blob' : Blob} {commitment commitment' : Bytes48}
  {auth auth' : Authority} {events trace : List Event}

structure Hash (base : Val) (s out : Cpu) (blob : Blob) (commitment : Bytes48)
    (auth : Authority) (events : List Event) : Prop where
  entry : CallerEntry base s (message blob commitment) 131200 auth
  observed : runObserved base (nativeCallCode (message blob commitment).bytes).length s = some (out, events)
  tape : events.map Event.instruction = nativeCallCode (message blob commitment).bytes
  result : NativeResult s out (message blob commitment).bytes
  platform : stablePlatform out = stablePlatform s
  digest : digestAt (byteView out.mem) (s.regs.get .rsi) =
    (Crypto.Reference.sha256 (message blob commitment)).2

private theorem written (m : Mem) (p : Val) (value : Crypto.Reference.Digest)
    (stores : outputBytes m p = EthLib.Base.packBytes value) :
    digestAt (byteView m) p = value := by
  have data := congrArg ByteArray.data stores
  change (Array.ofFn fun i : Fin 32 => UInt8.ofNat (m.read (p + BitVec.ofNat 64 i.val)).toNat) =
    value.toArray at data
  apply Vector.ext
  intro i hi
  have byte := congrArg (fun a : Array UInt8 => a[i]!) data
  dsimp only at byte
  rw [getElem!_pos _ _ (by simpa using hi), getElem!_pos _ _ (by simpa using hi), Array.getElem_ofFn] at byte
  simpa [digestAt, _root_.AES128GHASH.RV64.octets, UInt8.ofBitVec] using byte

theorem execute (entry : CallerEntry base s (message blob commitment) 131200 auth) :
    ∃ out events, Hash base s out blob commitment auth events := by
  obtain ⟨after, trace, execution, tape, result, steps, _⟩ :=
    native_observed_first_return_with_steps _ _ _ entry.native
  refine ⟨after, trace, entry, execution, tape, result, steps.platform (native_tape_platform _), ?_⟩
  simp only [Crypto.Reference.sha256, Crypto.Reference.digest, if_neg (Nat.not_le.mpr entry.limit)]
  exact written _ _ _ result.digest

theorem same_trace (left : Hash base s out blob commitment auth events)
    (right : Hash base t other blob' commitment' auth' trace)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (source : s.regs.get .rdi = t.regs.get .rdi)
    (dest : s.regs.get .rsi = t.regs.get .rsi)
    (link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)) :
    events = trace := by
  have same : PublicInputs s t :=
    ⟨stack, source, dest, left.entry.offset.trans right.entry.offset.symm, link⟩
  exact native_observed_trace_eq left.entry.native right.entry.native same (by rw [message_size, message_size])
    left.observed right.observed left.tape right.tape left.result right.result

theorem schedule (h : Hash base s out blob commitment auth events) {outer : BorrowScope}
    (env : Crypto.X86_64.Environment outer)
    (protected_ : ∀ p, protectedBytes base s 131200 p → outer.protected p)
    (exclusive : ∀ p, (borrowScope base s 131200).exclusive p → outer.exclusive p)
    (tick : Nat) (m : Mem) (same : KeepsBorrowed outer s.mem.read m.read) :
    ∃ final, runScheduled base (acceleratedSHAEnvironment env) events.length tick {s with mem := m} =
      some ({out with mem := final}, events) ∧ KeepsBorrowed outer out.mem.read final.read ∧
      ∀ e ∈ events, CallAccess outer e.report := by
  have grants := h.entry.trace_authority (native_observed_data_footprint h.entry.native h.observed h.tape)
  have code (j : Nat) (hj : j < functionBytes) : protectedBytes base s 131200 (base + BitVec.ofNat 64 j) :=
    .inl (.inl (.inr (caller_region_contains_offset _ h.entry.memory.imageValid j
      (Nat.lt_of_lt_of_le hj (show functionBytes ≤ image.size by decide +kernel)))))
  have localHash (e : Event) (he : e ∈ events) : localForm e.instruction = true := by
    have listed : e.instruction ∈ nativeCallCode (message blob commitment).bytes := by
      rw [← h.tape]
      exact List.mem_map_of_mem he
    exact List.all_eq_true.mp (native_tape_local _) _ listed
  have reads : TraceReads outer.protected events := fun e he p hp => protected_ p (grants.reads e he p hp).1
  obtain ⟨actual, path, cpu, frame⟩ := runObserved.replay (acceleratedSHAEnvironment env)
    (fun j hj => protected_ _ (code j hj)) h.observed localHash reads tick m (fun p hp => (same p hp).symm)
  have length := congrArg List.length h.tape
  rw [List.length_map] at length
  refine ⟨actual.mem, ?_, fun p hp => (frame p hp).symm, ?_⟩
  · rw [length, path]
    exact congrArg (fun state => some (state, events)) cpu
  · intro e he
    have fetched (event : Event) (seen : event ∈ events) (j : Nat) (hj : j < event.instruction.len) :
        protectedBytes base s 131200 (event.observation.pc + BitVec.ofNat 64 j) := by
      obtain ⟨off, bound, addr⟩ := runObserved.fetch_footprint h.observed event seen j hj
      rw [addr]
      exact code off bound
    have owned := grants.call_access fetched he
    refine ⟨?_, fun p hp => exclusive p (owned.2.1 p hp), owned.2.2⟩
    intro p hp
    rcases hp with ⟨j, hj, rfl⟩ | data
    · exact protected_ _ (fetched e he j hj)
    · exact protected_ _ (grants.reads e he p data).1

#print axioms execute
#print axioms same_trace
#print axioms schedule

end Crypto.Kzg.Challenge.X86_64.Accelerated
