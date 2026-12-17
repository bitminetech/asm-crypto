import Proofs.KzgComputeBlobKzgProof.RISCVClose
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64.SailPort

variable {base : Addr} {s t u v : CPU} {size k limit : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {m n : Machine} {es f : Record}

variable {image : HashImage}

def pointCode (s : CPU) := Crypto.KzgValidateG1.status (commitmentBytes s)

structure AcceptedOrRejected (c : Invocation rom base s size) (v : CPU) : Prop where
  fit : required ≤ size
  idle : Idle c v
  same : OutputSame c v
  resume : Resume s s v
  site : v.pc = base + (if pointCode s = 0 then 74#64 else 214#64)
  status : v.reg 10#5 = pointCode s
  setup : v.reg 9#5 = (buffers s size).settings
  scalar : v.reg 23#5 = (buffers s size).scalar.base
  blob : v.reg 18#5 = (buffers s size).input.base
  commitment : v.reg 19#5 = (buffers s size).encoded.base
  dest : v.reg 21#5 = (buffers s size).output.base
  poly : v.reg 22#5 = (buffers s size).poly.base

theorem Public.pointCode_eq (same : Public s t size) : pointCode s = pointCode t := by
  rw [pointCode,pointCode,same.point]

def pointLeg (base : Addr) (s : CPU) : Trace := pointTrace base

theorem Entered.validate (image : HashImage) (first : Entered c env m u)
    (fit : required ≤ size) :
    ∃ new w, Checked image c env (32 + 8) (record (opening s) ++ record (validateLeg base s)) new w ∧
      Validating c w := by
  have past := first.history image
  have pc : u.pc = base + 50#64 := by
    rw [first.site,if_neg (Nat.not_lt.mpr fit)]
  obtain ⟨new,w,turn⟩ :=
    launch_validate env (record (opening s)).length (env.board.of_system past.system) past.state first.idle fit first.resume pc first.setup first.input first.z first.work first.output
  have next := past.step turn.run (by change 6 ≤ 8;decide)
  exact ⟨_,_,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,
    turn.setup,turn.scalar,turn.blob,turn.commitment,turn.dest,turn.poly,turn.kept.same first.same⟩

theorem Validating.next {load : ValidationLoad c} (p : Checked image c env k es m u)
    (start : Validating c u)
    (run : ValidateRun (m := m) load start.call start.args env es.length f n v) :
    ∃ new w, Checked image c env (k + validateBound + 8) ((es ++ f) ++ record (pointLeg base s)) new w ∧
      AcceptedOrRejected c w := by
  have past := p.validate run
  obtain ⟨status,back,pc,possible,blob,key,dest,poly,scalar,setup⟩ := resume_validator start run
  obtain ⟨new,w,turn⟩ :=
    test_point env (es ++ f).length (env.board.of_system past.system) past.state (run.idle start.intact) back pc
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  refine ⟨_,_,next,start.call.fit,turn.idle,turn.kept.same (run.unchanged start.same),turn.resume,
    ?_,turn.status.trans status,turn.setup.trans (setup.trans start.setup),
    turn.scalar.trans (scalar.trans start.scalar),turn.blob.trans (blob.trans start.blob),
    turn.commitment.trans (key.trans start.commitment),turn.dest.trans (dest.trans start.dest),turn.poly.trans (poly.trans start.poly)⟩
  · rw [turn.pc,status]; rfl

#print axioms Validating.next
end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
