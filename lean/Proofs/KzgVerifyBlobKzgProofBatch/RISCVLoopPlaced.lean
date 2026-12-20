import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPlaced
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVReplay

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 62000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Poly1305.RISCV64 (execute CodeGrants)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsXmd.RISCV64 (br ins lift li)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
open PointArgs (Path)
theorem placed (l : Loop) {p : Dispatch.Placement} (profile : p ∈ riscvShaCalls) :
    Placed.checkFragment p (rvSite l).offset ((test l).map Crypto.AES128CTR.RISCV64.Op.core) = true ∧
    Placed.checkFragment p (rvSite l).backOffset ((back l).map Crypto.AES128CTR.RISCV64.Op.core) = true := by
  have all : riscvShaCalls.all (fun q =>
      Placed.checkFragment q (rvSite l).offset ((test l).map Crypto.AES128CTR.RISCV64.Op.core) &&
      Placed.checkFragment q (rvSite l).backOffset ((back l).map Crypto.AES128CTR.RISCV64.Op.core)) = true := by
    cases l <;> decide +kernel
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ profile)

#print axioms placed

theorem placed_test (l : Loop) (base : Addr) (s : CPU) {p : Dispatch.Placement} (profile : p ∈ riscvShaCalls)
    (pc : s.pc = base + BitVec.ofNat 64 (rvSite l).offset)
    (code : Placed.Installed p base s) (entry : CodeGrants (Calls.bytes p) base s)
    (data : DataGrants ((test l).map Crypto.AES128CTR.RISCV64.Op.core) s) :
    Path p base s (Crypto.Poly1305.RISCV64.observations (test l) s) (execute (test l) s) := by
  have run := Placed.fragment_replay (placed l profile).1 pc code entry data
  cases l <;> exact run

#print axioms placed_test

theorem placed_back (l : Loop) (base : Addr) (s : CPU) {p : Dispatch.Placement} (profile : p ∈ riscvShaCalls)
    (pc : s.pc = base + BitVec.ofNat 64 (rvSite l).backOffset)
    (code : Placed.Installed p base s) (entry : CodeGrants (Calls.bytes p) base s)
    (data : DataGrants ((back l).map Crypto.AES128CTR.RISCV64.Op.core) s) :
    Path p base s (Crypto.Poly1305.RISCV64.observations (back l) s) (execute (back l) s) := by
  have run := Placed.fragment_replay (placed l profile).2 pc code entry data
  rw [Crypto.AES128CTR.RISCV64.run_core] at run
  cases l <;> exact run

#print axioms placed_back

end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops
