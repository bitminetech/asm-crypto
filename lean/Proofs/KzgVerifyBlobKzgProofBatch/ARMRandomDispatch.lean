import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomHash
import Proofs.KzgVerifyBlobKzgProofBatch.RandomValue
import Proofs.ARM64.ImportedConfidentialCall

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.NativeHash

open Crypto.Baseline (Region Address Authority)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.HMACSHA256.ARM64 (ShaResources establish_sha_entry ShaCallResult sha_actual_call)
open Arm64 (State)
open Crypto.ARM64.Imported

abbrev Log := List InstructionObservation

inductive Run (base : Address) (msg : ByteList) (a : Authority) (fast : Bool) (s u : State) : Log → Prop where
  | scalar {log} (slow : fast = false) (ran : ShaCallResult base s u msg log) : Run base msg a fast s u log
  | hardware {log} (quick : fast = true) (ran : Hash base s u msg a log) :
      Run base msg a fast s u (log.map Crypto.ARM64.SHA.Event.observation)

structure Resources (base : Address) (msg : ByteList) (a : Authority) (fast : Bool) (s : State) : Prop where
  slow : fast = false → ShaResources base s msg.size
  quick : fast = true → EncodedByteList s.mem (s.readReg64 .x0) msg →
    Crypto.ARM64.SHA.CallerEntry base s msg msg.size a

variable {base : Address} {s u t z : State} {m b : ByteList} {l k : Log}
  {r : Region} {n : Nat} {batch : Batch} {auth other : Authority} {fast : Bool}

theorem Resources.run (h : Resources base (Transcript.request batch) auth fast s)
    (msg : Transcript.Message r n batch)
    (input : EncodedByteList s.mem (s.readReg64 .x0) (Transcript.request batch))
    (pc : s.pc = base) (live : s.status = .Running) :
    ∃ u l, Run base (Transcript.request batch) auth fast s u l := by
  cases speed : fast with
  | false =>
    have entry := establish_sha_entry msg.fits (Nat.le_refl _) msg.small msg.limit input (h.slow speed) pc live
    obtain ⟨out,events,ran⟩ := sha_actual_call entry
    exact ⟨out,_,.scalar rfl ran⟩
  | true =>
    obtain ⟨out,events,ran⟩ := execute (h.quick speed input)
    exact ⟨out,_,.hardware rfl ran⟩

theorem Run.digest (h : Run base m auth fast s u l) :
    digestAt u.mem (s.readReg64 .x1) = (Crypto.Reference.sha256 m).2 := by
  cases h with
  | scalar _ ran => exact Crypto.Kzg.Challenge.digest_matches _ _ _ ran.digest
  | hardware _ ran => exact ran.digest

theorem Run.public (h : Run base m auth fast s u l) (g : Run base b other fast t z k)
    (len : m.bytes.size = b.bytes.size) (offset : m.offset = b.offset)
    (stack : s.sp = t.sp) (src : s.readReg64 .x0 = t.readReg64 .x0)
    (dst : s.readReg64 .x1 = t.readReg64 .x1) (link : s.readReg64 .lr = t.readReg64 .lr) :
    l = k := by
  cases h with
  | scalar slow first =>
    cases g with
    | hardware fast _ => simp [slow] at fast
    | scalar _ second =>
      obtain ⟨e,one⟩ := first.caller
      obtain ⟨f,two⟩ := second.caller
      have agree : SamePublicCall s t := ⟨src,dst,stack,link,
        one.offsetValue.trans ((congrArg (BitVec.ofNat 64) offset).trans two.offsetValue.symm)⟩
      exact (sha256_observations_equal base s t _ _
        (caller_entry_inputs _ _ _ e one) (caller_entry_inputs _ _ _ f two)
        agree len u z _ _ first.trace second.trace).1
  | hardware fast first =>
    cases g with
    | scalar slow _ => simp [fast] at slow
    | hardware _ second =>
      exact congrArg (List.map Crypto.ARM64.SHA.Event.observation) (same_trace first second
        len offset stack src dst link)

#print axioms Resources.run
#print axioms Run.digest
#print axioms Run.public
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.NativeHash
