import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidationRun

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate
open Crypto.Baseline (Address Region Authority)
open PointArgs
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsKeyValidatePoint.RISCV64 (callerInput callerOutput)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Kzg.VerifyBlobKzgProof (PointResult)
open Crypto.BlsG1Uncompress.ARM64 (read_word_bytes words_of_same_cells)

variable {r : PointRow} {base : Address} {p : Placement} {s u : CPU}

open Crypto.KzgValidateG1.RISCV64 (scopeAt Execution)
open Crypto.BlsCoreVerify.RISCV64.Stages (Allowed keyAfter key_outside)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live)
open Crypto.BlsG2Decode.RISCV64 (nested)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point (resumed result)


open EthLib.Cryptography.Kzg (Bytes48)


open Crypto.RISCV64.SailPort (Machine)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point (reg bytes)
structure Decoder (r : PointRow) (p : Placement) (base k : Address) (b : Bytes48)
    (s : CPU) where
  start : Start r p base s
  valid : r.Valid
  stack : s.reg 2#5 = k
  data : r.read s.mem = b
  actual : CPU
  launched : Start r p base actual
  site : PointSite (target base) (launch r.proof p base actual)
  parent : Crypto.Baseline.BorrowScope
  ambient : Ambient parent
  tick : Nat
  machine : Machine
  inside : Included (scopeAt (target base) (launch r.proof p base actual)) parent
  live : Live parent machine (launch r.proof p base s) (launch r.proof p base actual)

variable {k : Address} {b : Bytes48} {t : CPU}

theorem Decoder.source (h : Decoder r p base k b s) :
    callerBytes (launch r.proof p base h.actual) = b :=
  (bytes (h.launched.enter.2.1.resources h.valid h.site) h.live.agree h.inside).trans
    (h.start.bytes.trans h.data)

theorem Decoder.sp (h : Decoder r p base k b s) : h.actual.reg 2 = k :=
  h.launched.enter.2.2.1.symm.trans
    ((reg h.live.agree 2).trans (h.start.enter.2.2.1.trans h.stack))

#print axioms Decoder.source
#print axioms Decoder.sp

theorem Decoder.pair (h : Decoder r p base k b s) (g : Decoder r p base k b t) :
    ∃ args body u z, Stage r p base s args body u ∧ Stage r p base t args body z ∧
      u.reg 10#5 = Crypto.KzgValidateG1.status b ∧
      z.reg 10#5 = Crypto.KzgValidateG1.status b := by
  obtain ⟨args,body,f,j,y,w,_,one,two⟩ :=
    h.launched.pair h.valid g.launched (h.sp.trans g.sp.symm) h.site g.site
      (h.source.trans g.source.symm) (nested h.ambient h.inside h.tick).schedule
      (nested g.ambient g.inside g.tick).schedule h.live.board g.live.board h.live.state g.live.state
  let u := keyAfter (scopeAt (target base) (launch r.proof p base h.actual)) (launch r.proof p base s) y
  let z := keyAfter (scopeAt (target base) (launch r.proof p base g.actual)) (launch r.proof p base t) w
  have left : Stage r p base s args body u :=
    .call (ctx := h.ambient) (tick := h.tick) h.start h.valid h.launched h.site h.inside h.live one
  have other : Stage r p base t args body z :=
    .call (ctx := g.ambient) (tick := g.tick) g.start g.valid g.launched g.site g.inside g.live two
  exact ⟨args,body,u,z,left,other,
    left.post.2.1.1.trans (congrArg Crypto.KzgValidateG1.status h.data),
    other.post.2.1.1.trans (congrArg Crypto.KzgValidateG1.status g.data)⟩

#print axioms Decoder.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate
