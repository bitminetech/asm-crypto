import Proofs.KzgComputeCellsAndKzgProofs.X86Complete
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
open EthLib.Cryptography.Kzg (TrustedSetup)
variable {st otherSetup : TrustedSetup}

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size k : Nat} {es : Trace}
    {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}
    {env : Environment c} {alt : Environment d}

theorem Public.legs (same : Public s t size) (base : Val) :
    tinyLeg base s = tinyLeg base t ∧ parseLeg base s = parseLeg base t ∧
    statusLeg base s = statusLeg base t ∧ coeffLeg base s = coeffLeg base t ∧
    fk20Leg base s = fk20Leg base t ∧ successLeg base s = successLeg base t := by
  simp only [tinyLeg,parseLeg,statusLeg,coeffLeg,fk20Leg,successLeg,same.stack,and_self]

private abbrev prefixLength (_ : Checked c env k es u) := es.length

theorem Public.world (same : Public s t size) {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}
    (west : Library c st) (east : Library d otherSetup)
    (image : retained c = retained d) (auth : c.authority = d.authority) (fit : required ≤ size) :
    west.world fit = east.world fit := by
  have frames : reserve s = reserve t := by rw [reserve,reserve,same.stack_eq]
  have region : Mount.region c = Mount.region d := by
    rw [Mount.region, Mount.region, same.areas,frames,image]
  unfold Library.world Mount.world
  congr 1 <;> first | exact frames | rw [same.areas] | rw [auth,region]

theorem paired (c : Invocation rom profile base s size) (d : Invocation rom profile base t size)
    (west : Library c st) (east : Library d otherSetup) (image : retained c = retained d) (auth : c.authority = d.authority)
    (env : Environment c) (alt : Environment d)
    (same : Public s t size) :
    ∃ limit events x y, Done st c env limit events x ∧ Done otherSetup d alt limit events y := by
  obtain ⟨tiny,parse,status,coeff,fk20,success⟩ := same.legs base
  have initial := same.begin c d
  obtain ⟨_,first⟩ := c.starting env
  obtain ⟨_,second⟩ := d.starting alt
  by_cases short : size < required
  · obtain ⟨_,p,left⟩ := first.tiny (st := st) short
    obtain ⟨_,q,right⟩ := second.tiny (st := otherSetup) short
    rw [← initial,← tiny] at q
    exact ⟨_,same.exit p q left right⟩
  have fit := Nat.le_of_not_gt short
  obtain ⟨_,p,a⟩ := first.parse fit
  obtain ⟨_,q,b⟩ := second.parse fit
  rw [← initial,← parse] at q
  obtain ⟨_,_,_,pa0,pb0⟩ :=
    parse_pair (h := a.call) (args := a.args) (g := b.call) (other := b.args)

      (env := env) (alt := alt) (tick := prefixLength p)
      (same.parse a b)
  obtain ⟨_,v,i⟩ := a.next p pa0
  obtain ⟨_,w,j⟩ := b.next q pb0
  rw [← status] at w
  by_cases ok : codeFor s = 0
  · obtain ⟨_,r,e⟩ := i.proceed v ok
    obtain ⟨_,s₁,f⟩ := j.proceed w (same.code.symm.trans ok)
    rw [← coeff] at s₁
    obtain ⟨_,_,_,_,pa1,pb1⟩ :=
      coeff_pair (h := e.call) (args := e.args) (g := f.call) (other := f.args)
        (canonical := e.canonical) (valid := f.canonical)
        (env := env) (alt := alt) (tick := prefixLength r)
        (same.coeff e f)
    obtain ⟨_,x,g⟩ := e.next west r pa1
    obtain ⟨_,y,h⟩ := f.next east s₁ pb1
    rw [← fk20] at y
    obtain ⟨_,_,_,pa2,pb2⟩ :=
      Gate.pair (g.gate west) (h.gate east) env alt (prefixLength x)
        (same.fk20 g h west east (same.world west east image auth fit) image)
    obtain ⟨_,z,l⟩ := g.next x west pa2
    obtain ⟨_,w,m⟩ := h.next y east pb2
    rw [← success] at w
    exact ⟨_,same.exit z w l m⟩
  · have bad : codeFor t ≠ 0 := by rw [← same.code];exact ok
    exact ⟨_,same.exit v w (i.failed (st := st) ok) (j.failed (st := otherSetup) bad)⟩

#print axioms paired

end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
