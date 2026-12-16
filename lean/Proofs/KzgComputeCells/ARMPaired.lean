import Proofs.KzgComputeCells.ARMComplete
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Arm64 (State)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

variable {base : Word} {s t u v : State} {size k : Nat} {es : Trace}
    {c : Invocation base s size} {d : Invocation base t size}
    {env : Environment base s size} {alt : Environment base t size} {fpcr : BitVec 32} {fp : BitVec 32}

theorem Public.legs (same : Public s t size) (base : Word) :
    tinyLeg base s = tinyLeg base t ∧ parseLeg base s = parseLeg base t ∧
    statusLeg base s = statusLeg base t ∧ coeffLeg base s = coeffLeg base t ∧
    extendLeg base s = extendLeg base t ∧ successLeg base s = successLeg base t := by
  simp only [tinyLeg,parseLeg,statusLeg,coeffLeg,extendLeg,successLeg,same.stack_eq,same.code,and_self]

private abbrev prefixLength (_ : Checked c env fpcr k es u) := es.length

private theorem narrowed {c d : Crypto.Kzg.BlobToPoly.ARM64.Invocation base}
    (same : Crypto.Kzg.BlobToPoly.ARM64.SamePublic c d) :
    Crypto.Kzg.BlobToPoly.ARM64.SamePublic c.borrowed d.borrowed :=
  ⟨same.stack,same.output,same.input,same.countPointer,same.count,same.link,
   (Crypto.Kzg.BlobToPoly.ARM64.borrowed_inputs c).trans (same.encodings.trans (Crypto.Kzg.BlobToPoly.ARM64.borrowed_inputs d).symm)⟩

theorem paired (c : Invocation base s size) (d : Invocation base t size)
    (env : Environment base s size) (alt : Environment base t size) (fpcr : BitVec 32) (fp : BitVec 32)
    (same : Public s t size) :
    ∃ limit events x y, Done c env fpcr limit events x ∧ Done d alt fp limit events y := by
  obtain ⟨tiny,parse,status,coeff,extend,success⟩ := same.legs base
  have initial := same.begin c d
  obtain ⟨_,first⟩ := c.starting env
  obtain ⟨_,second⟩ := d.starting alt
  by_cases short : size < required
  · obtain ⟨_,p,left⟩ := first.tiny fpcr short
    obtain ⟨_,q,right⟩ := second.tiny fp short
    rw [← initial,← tiny] at q
    exact ⟨_,same.exit p q left right⟩
  have fit := Nat.le_of_not_gt short
  obtain ⟨_,p,a⟩ := first.parse fpcr fit
  obtain ⟨_,q,b⟩ := second.parse fp fit
  rw [← initial,← parse] at q
  obtain ⟨_,_,_,pa0,pb0⟩ :=
    parse_pair (h := a.call) (args := a.args) (g := b.call) (other := b.args)

      (env := env) (alt := alt) (tick := prefixLength p)
      (narrowed (same.parse a b))
  obtain ⟨_,v,i⟩ := a.next p pa0
  obtain ⟨_,w,j⟩ := b.next q pb0
  rw [← status] at w
  by_cases ok : codeFor s = 0
  · obtain ⟨_,r,e⟩ := i.proceed v ok
    obtain ⟨_,s₁,f⟩ := j.proceed w (same.code.symm.trans ok)
    rw [← coeff] at s₁
    obtain ⟨_,_,_,_,_,pa1,pb1⟩ :=
      coeff_pair (h := e.call) (args := e.args) (g := f.call) (other := f.args)
        (canonical := e.canonical) (valid := f.canonical)
        (env := env) (alt := alt) (tick := prefixLength r) (fpcr := fpcr) (fp := fp)
        (same.coeff e f)
    obtain ⟨_,x,g⟩ := e.next r pa1
    obtain ⟨_,y,h⟩ := f.next s₁ pb1
    rw [← extend] at y
    obtain ⟨_,_,_,_,pa2,pb2⟩ :=
      extend_pair (h := g.call) (args := g.args) (g := h.call) (other := h.args)
        (canonical := g.canonical) (valid := h.canonical)
        (env := env) (alt := alt) (tick := prefixLength x) (fpcr := fpcr) (fp := fp)
        (same.extend g h)
    obtain ⟨_,z,l⟩ := g.next x pa2
    obtain ⟨_,w,m⟩ := h.next y pb2
    rw [← success] at w
    exact ⟨_,same.exit z w l m⟩
  · have bad : codeFor t ≠ 0 := by rw [← same.code];exact ok
    exact ⟨_,same.exit v w (i.failed ok) (j.failed bad)⟩

#print axioms paired

end Crypto.Kzg.ComputeCells.ARM64
