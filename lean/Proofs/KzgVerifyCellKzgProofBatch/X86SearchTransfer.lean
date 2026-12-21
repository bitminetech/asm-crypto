import Proofs.KzgVerifyCellKzgProofBatch.X86SearchStatic
import Proofs.KzgVerifyCellKzgProofBatch.TableRanges

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64
open Entrance.Blocks (Context)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Table (Prefix)
open Entrance (stack)
open Entrance.Rows


variable {c : Context} {l : Layout} {v : Input} {p : Prefix}
  {key : KZGCommitment} {s u t : Cpu}

namespace Entrance.Search

theorem Positioned.granted {k : Crypto.BlsMillerLoop.Stack} (h : Positioned c l v k p key s)
    (a : Permissions c l v k)
    (target : canonical (c.base + 518#64) = true)
    (back : canonical (c.base + BitVec.ofNat 64 (site .commitments).start) = true)
    (rights : Native.Rights c.auth (accepted p.keys key s) increment.ops) :
    Continue c l v k p key s :=
  ⟨h,h.snapshot.permissions a,target,back,rights⟩

#print axioms Positioned.granted
end Entrance.Search

end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64
