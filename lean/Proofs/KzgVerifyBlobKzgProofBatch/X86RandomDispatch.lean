import Proofs.KzgVerifyBlobKzgProofBatch.X86RandomHash
import Proofs.KzgVerifyBlobKzgProofBatch.RandomValue
import Proofs.KzgCellChallenge.X86Dispatch

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.NativeHash

open Crypto.Baseline (Region Address Authority)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.HMACSHA256.X86_64 (ShaResources establish_sha_entry)
open X86
open Crypto.X86_64 (Event NativeSerial SameContext byteView)
open Crypto.Kzg.CellChallenge.X86_64 (recordSHA)

abbrev Log := List Event

inductive Run (base : Address) (msg : ByteList) (a : Authority) (fast : Bool) (s u : Cpu) : Log → Prop where
  | scalar {log} (slow : fast = false) (ran : NativeSerial base s u msg msg.size a log) : Run base msg a fast s u log
  | hardware {log} (quick : fast = true) (ran : Hash base s u msg a log) :
      Run base msg a fast s u (log.map recordSHA)

structure Resources (base : Address) (msg : ByteList) (a : Authority) (fast : Bool) (s : Cpu) : Prop where
  slow : fast = false → ShaResources base s msg msg.size a
  quick : fast = true → EncodedByteList (byteView s.mem) (s.regs.get .rdi) msg →
    Crypto.X86_64.SHA.CallerEntry base s msg msg.size a
  canonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

variable {base : Address} {s u t z : Cpu} {m b : ByteList} {l k : Log}
  {r : Region} {n : Nat} {batch : Batch} {auth other : Authority} {fast : Bool}

theorem Resources.run (h : Resources base (Transcript.request batch) auth fast s)
    (msg : Transcript.Message r n batch)
    (input : EncodedByteList (byteView s.mem) (s.regs.get .rdi) (Transcript.request batch))
    (pc : s.rip = base) (live : s.ms = none) :
    ∃ u l, Run base (Transcript.request batch) auth fast s u l := by
  cases speed : fast with
  | false =>
    have entry := establish_sha_entry msg.fits (Nat.le_refl _) msg.small msg.limit input (h.slow speed) pc live h.canonical
    obtain ⟨out,ran⟩ := Crypto.X86_64.sha256_native_serial entry
    exact ⟨out,_,.scalar rfl ran⟩
  | true =>
    obtain ⟨out,events,ran⟩ := execute (h.quick speed input)
    exact ⟨out,_,.hardware rfl ran⟩

theorem Run.digest (h : Run base m auth fast s u l) :
    digestAt (byteView u.mem) (s.regs.get .rsi) = (Crypto.Reference.sha256 m).2 := by
  cases h with
  | scalar _ ran => exact Crypto.Kzg.Challenge.digest_matches _ _ _ ran.result.digest
  | hardware _ ran => exact ran.digest

theorem Run.public (h : Run base m auth fast s u l) (g : Run base b other fast t z k)
    (pub : SameContext s t m b) :
    l = k := by
  cases h with
  | scalar slow first =>
    cases g with
    | hardware fast _ => simp [slow] at fast
    | scalar _ second =>
      exact first.publicTrace.trans ((Crypto.X86_64.same_call_events pub).trans second.publicTrace.symm)
  | hardware fast first =>
    cases g with
    | scalar slow _ => simp [fast] at slow
    | hardware _ second =>
      exact congrArg (List.map recordSHA) (same_trace first second
        pub.count pub.offset pub.stack pub.input pub.output pub.link)

#print axioms Resources.run
#print axioms Run.digest
#print axioms Run.public
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.NativeHash
