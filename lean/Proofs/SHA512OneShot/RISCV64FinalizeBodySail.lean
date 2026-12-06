import Proofs.SHA512OneShot.RISCV64PadBlockSail
import Proofs.SHA512OneShot.RISCV64FinalizeBlocksSail
import Proofs.SHA512OneShot.RISCV64FinalizeDigestSail
import Proofs.SHA512OneShot.RISCV64FinalizeBody

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.Reference.SHA512Block (Block)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace)

structure FinalBodyPlacement (s : CPU) (count : BitVec 64) where
  pad : PaddedPlacement s count
  optional : PrepareLengthPlacement (padBlock s (count.toNat % 128)) count
  digest : FinalDigestPlacement (finalLengthEntry s (count.toNat % 128))

set_option maxRecDepth 8192 in
theorem finalBody_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (count : BitVec 64) (firstS firstT lastS lastT : Block)
    (ps : FinalBodyPlacement s count) (pt : FinalBodyPlacement t count)
    (is : FinalBodyInput s count firstS lastS) (it : FinalBodyInput t count firstT lastT)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (same : PublicFlow [0, 2, 10, 11] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (finalBody s (count.toNat % 128)) ∧
      BorrowedSailTrace b.protected t es (finalBody t (count.toNat % 128)) ∧
      PublicFlow [0, 2, 5, 8, 9] (finalBody s (count.toNat % 128)) (finalBody t (count.toNat % 128)) ∧
      es.length ≤ 40960 := by
  obtain ⟨_, padS, padT, pad, p⟩ := padBlock_sailTracePublic count ps.pad pt.pad rs rt same is.stored it.stored
  obtain ⟨_, extraS, extraT, extra, e⟩ := prepareLength_sailTracePublic count firstS firstT ps.optional pt.optional
    (rs.preserved padS.permissions) (rt.preserved padT.permissions) pad is.paddedCount it.paddedCount is.extra it.extra
  have startS := padS.append extraS
  have startT := padT.append extraT
  obtain ⟨_, outS, outT, done, n⟩ := finishDigest_sailTracePublic ps.digest pt.digest lastS lastT is.final it.final
    (rs.preserved startS.permissions) (rt.preserved startT.permissions) extra count count is.lastCount it.lastCount
  refine ⟨_, startS.append outS, startT.append outT, done, ?_⟩
  simp only [List.length_append]
  omega

end Crypto.SHA512OneShot.RISCV64
