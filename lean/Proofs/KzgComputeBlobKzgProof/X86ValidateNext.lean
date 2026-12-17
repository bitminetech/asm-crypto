import Proofs.KzgComputeBlobKzgProof.X86Close
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size k limit : Nat}
    {c : Invocation rom profile base s size} {env : Environment c} {es f : Record}

variable {image : HashImage}

def pointCode (s : Cpu) := Crypto.KzgValidateG1.status (commitmentBytes s)

structure AcceptedOrRejected (c : Invocation rom profile base s size) (v : Cpu) : Prop where
  fit : required ≤ size
  idle : Idle c v
  same : OutputSame c v
  resume : Resume s s v
  site : v.rip = base + (if pointCode s = 0 then 84#64 else 232#64)
  status : v.regs.get .rax = pointCode s
  setup : v.regs.get .rbx = (buffers s size).settings
  blob : v.regs.get .rbp = (buffers s size).input.base
  commitment : v.regs.get .r12 = (buffers s size).encoded.base
  dest : v.regs.get .r14 = (buffers s size).output.base
  poly : v.regs.get .r13 = (buffers s size).poly.base

theorem Public.pointCode_eq (same : Public s t size) : pointCode s = pointCode t := by
  rw [pointCode,pointCode,same.point]

def pointLeg (base : Val) (s : Cpu) : Trace := pointTrace base

theorem Entered.validate (image : HashImage) (first : Entered c env u)
    (entry : X86.canonical (validateBase base) = true)
    (fit : required ≤ size) :
    ∃ w, Checked image c env (32 + 8) (record (opening s) ++ record (validateLeg base s)) w ∧
      Validating c w := by
  have past := first.history image
  have pc : u.rip = base + 56#64 := by
    rw [first.site,if_neg (Nat.not_lt.mpr fit)]
  obtain ⟨w,turn⟩ :=
    launch_validate env (record (opening s)).length entry first.idle fit first.resume pc first.setup first.input first.z first.work first.output
  have next := past.step turn.run (by change 4 ≤ 8;decide)
  rw [first.resume.stack] at next
  exact ⟨_,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,
    turn.setup,turn.blob,turn.commitment,turn.dest,turn.poly,turn.kept.same first.same⟩

theorem Validating.next {load : ValidationLoad c} (p : Checked image c env k es u)
    (start : Validating c u)
    (run : ValidateRun load start.call start.args env es.length f v) :
    ∃ w, Checked image c env (k + validateBound profile + 8) ((es ++ f) ++ record (pointLeg base s)) w ∧
      AcceptedOrRejected c w := by
  have past := p.validate run
  obtain ⟨status,back,pc,possible,blob,key,dest,poly,setup⟩ := resume_validator start run
  obtain ⟨w,turn⟩ :=
    test_point env (es ++ f).length (run.idle start.intact) back pc possible
  have next := past.step turn.run (by change 2 ≤ 8;decide)
  refine ⟨_,next,start.call.fit,turn.idle,turn.kept.same (run.unchanged start.same),turn.resume,
    ?_,turn.status.trans status,turn.setup.trans (setup.trans start.setup),
    turn.blob.trans (blob.trans start.blob),
    turn.commitment.trans (key.trans start.commitment),turn.dest.trans (dest.trans start.dest),turn.poly.trans (poly.trans start.poly)⟩
  · rw [turn.pc,status]; rfl

#print axioms Validating.next
end Crypto.Kzg.ComputeBlobKzgProof.X86_64
