import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearPair

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)


open Crypto.Poly1305.RISCV64 (execute_append)

structure Stable (s t : CPU) : Prop where
  cfg : t.reg 9 = s.reg 9
  blobs : t.reg 18 = s.reg 18
  keys : t.reg 19 = s.reg 19
  proofs : t.reg 20 = s.reg 20
  scratch : t.reg 21 = s.reg 21
  out : t.reg 22 = s.reg 22
  count : t.reg 23 = s.reg 23
  cg : t.reg 25 = s.reg 25
  pg : t.reg 26 = s.reg 26
  zs : t.reg 27 = s.reg 27
  ys : t.reg 8 = s.reg 8

theorem Stable.trans {s t u : CPU} (a : Stable s t) (b : Stable t u) : Stable s u :=
  ⟨b.cfg.trans a.cfg,
    b.blobs.trans a.blobs,
    b.keys.trans a.keys,
    b.proofs.trans a.proofs,
    b.scratch.trans a.scratch,
    b.out.trans a.out,
    b.count.trans a.count,
    b.cg.trans a.cg,
    b.pg.trans a.pg,
    b.zs.trans a.zs,
    b.ys.trans a.ys⟩

theorem frontStable (l : Linear) (s : CPU) :
    Stable s (execute (fetch l) s) := by
  cases l <;> constructor <;> simp (config := {decide := true}) [execute,fetch,
    add,mov,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Crypto.RISCV64.Width.load,CPU.advance,CPU.put,CPU.reg]

theorem backStable (s : CPU) :
    Stable s (execute (store ++ arrange) s) := by
  constructor <;> simp (config := {decide := true}) [execute,store,arrange,add,li,mov,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Crypto.RISCV64.Width.store,CPU.advance,CPU.write,CPU.put,CPU.reg]

theorem launchStable (l : Linear) (p : Placement) (base : BitVec 64) (s : CPU) :
    Stable s (launch l p base s) := by
  have a := frontStable l s
  have b := backStable (execute (fetch l) s)
  rw [launch,ops,List.append_assoc,execute_append]
  apply (a.trans b).trans
  constructor <;> simp (config := {decide := true}) [Calls.entered,CPU.put,CPU.reg]

#print axioms Stable.trans
#print axioms frontStable
#print axioms backStable
#print axioms launchStable
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open Crypto.Baseline (Region)
open Records (Context Events)
open Crypto.RISCV64 (CPU)

theorem Run.stable {ctx : Context} {rom : Rom} {l : Linear} {r : Region} {n : Nat}
    {s u : CPU} {a : Batch} {trace : Trace} (h : Run ctx rom l r n a s trace u) :
    LinearArgs.Stable s u := by
  cases h with
  | mk site inputs path =>
    have head : LinearArgs.Stable s site.cpu := by
      rw [site.atCall]
      exact LinearArgs.launchStable _ _ _ _
    exact head.trans ⟨path.returned.saved 2,
    path.returned.saved 3,
    path.returned.saved 4,
    path.returned.saved 5,
    path.returned.saved 6,
    path.returned.saved 7,
    path.returned.saved 8,
    path.returned.saved 10,
    path.returned.saved 11,
    path.returned.saved 12,
    path.returned.saved 1⟩

#print axioms Run.stable
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage
