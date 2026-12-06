import Proofs.KzgChallenge.HashDigest
import Proofs.KzgChallenge.X86Fragments
import Proofs.HMACSHA256.X86ShaEntry

namespace Crypto.Kzg.Challenge.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.X86_64 (ShaResources establish_sha_entry)
open Crypto.X86_64 (Event NativeSerial SameContext byteView sha256_native_serial callEvents same_call_events)
open Crypto.Kzg.FrFromDigest (digestAt)
open EthLib.Cryptography.Kzg (Blob Bytes48)

theorem execute_hash {base : Val} {s : Cpu} (blob : Blob) (commitment : Bytes48)
    (pc : s.rip = base) (live : s.ms = none)
    (encoding : EncodedByteList (byteView s.mem) (s.regs.get .rdi) (message blob commitment))
    {authority : Authority} (rights : ShaResources base s (message blob commitment) 131200 authority)
    (returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    ∃ out events, NativeSerial base s out (message blob commitment) 131200 authority events ∧
      digestAt (byteView out.mem) (s.regs.get .rsi) = (Crypto.Reference.sha256 (message blob commitment)).2 := by
  have size : (message blob commitment).bytes.size < 2 ^ 61 := by rw [message_size]; decide
  have entry := establish_sha_entry (message_well_formed blob commitment) (by change 131200 ≤ 131200; decide) (by change 131200 < 2 ^ 64; decide)
    size encoding rights pc live returnCanonical
  obtain ⟨out, ran⟩ := sha256_native_serial entry
  exact ⟨out, _, ran, digest_matches _ _ _ ran.result.digest⟩

theorem hash_public {base : Val} {sa sb ta tb : Cpu} {a b : Blob} {p q : Bytes48}
    {authorityA authorityB : Authority} {left right : List Event}
    (ranA : NativeSerial base sa ta (message a p) 131200 authorityA left)
    (ranB : NativeSerial base sb tb (message b q) 131200 authorityB right)
    (same : SameContext sa sb (message a p) (message b q)) : left = right :=
  ranA.publicTrace.trans ((same_call_events same).trans ranB.publicTrace.symm)

end Crypto.Kzg.Challenge.X86_64
