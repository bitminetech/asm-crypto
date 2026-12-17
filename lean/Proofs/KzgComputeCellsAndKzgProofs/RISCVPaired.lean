import Proofs.KzgComputeCellsAndKzgProofs.RISCVComplete
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
open EthLib.Cryptography.Kzg (TrustedSetup)
variable {st otherSetup : TrustedSetup}

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort

variable {base : Addr} {s t u v : CPU} {size k : Nat} {es : Trace}
    {c : Invocation rom base s size} {d : Invocation rom base t size}
    {env : Environment rom base s size} {alt : Environment rom base t size} {m n : Machine}

theorem Public.legs (same : Public s t size) (base : Addr) :
    tinyLeg base s = tinyLeg base t ∧ parseLeg base s = parseLeg base t ∧
    statusLeg base s = statusLeg base t ∧ coeffLeg base s = coeffLeg base t ∧
    fk20Leg base s = fk20Leg base t ∧ successLeg base s = successLeg base t := by
  simp only [tinyLeg,parseLeg,statusLeg,coeffLeg,fk20Leg,successLeg,and_self]

private abbrev prefixLength (_ : Checked c env k es m u) := es.length

private theorem narrowed {c d : Crypto.Kzg.BlobToPoly.RISCV64.Invocation base}
    (same : Crypto.Kzg.BlobToPoly.RISCV64.SamePublic c d) :
    Crypto.Kzg.BlobToPoly.RISCV64.SamePublic c.borrowed d.borrowed :=
  ⟨same.stack,same.output,same.input,same.countPointer,same.count,same.link,
   (Crypto.Kzg.BlobToPoly.RISCV64.borrowed_inputs c).trans (same.encodings.trans (Crypto.Kzg.BlobToPoly.RISCV64.borrowed_inputs d).symm)⟩

theorem Public.world (same : Public s t size) {c : Invocation rom base s size} {d : Invocation rom base t size}
    (west : Library c st) (east : Library d otherSetup)
    (image : retained c = retained d) (fit : required ≤ size) :
    west.world fit = east.world fit := by
  have frames : reserve s = reserve t := by rw [reserve,reserve,same.stack_eq]
  unfold Library.world Mount.world
  congr 1 <;> first | exact frames | rw [same.areas]

theorem paired (c : Invocation rom base s size) (d : Invocation rom base t size)
    (west : Library c st) (east : Library d otherSetup) (image : retained c = retained d)
    (env : Environment rom base s size) (alt : Environment rom base t size)
    (same : Public s t size) :
    ∃ limit events x y, Done st c env limit events x ∧ Done otherSetup d alt limit events y := by
  obtain ⟨tiny,parse,status,coeff,fk20,success⟩ := same.legs base
  have initial := same.begin c d
  obtain ⟨_,_,first⟩ := c.starting env
  obtain ⟨_,_,second⟩ := d.starting alt
  by_cases short : size < required
  · obtain ⟨_,_,p,left⟩ := first.tiny (st := st) short
    obtain ⟨_,_,q,right⟩ := second.tiny (st := otherSetup) short
    rw [← initial,← tiny] at q
    exact ⟨_,same.exit p q left right⟩
  have fit := Nat.le_of_not_gt short
  obtain ⟨_,_,p,a⟩ := first.parse fit
  obtain ⟨_,_,q,b⟩ := second.parse fit
  rw [← initial,← parse] at q
  obtain ⟨_,_,_,_,_,pa0,pb0⟩ :=
    parse_pair (h := a.call) (args := a.args) (g := b.call) (other := b.args)

      (env := env) (alt := alt) (tick := prefixLength p)
      (board := env.board.of_system p.system) (initial := p.state)
      (bd := alt.board.of_system q.system) (init := q.state)
      (narrowed (same.parse a b))
  obtain ⟨_,_,v,i⟩ := a.next p pa0
  obtain ⟨_,_,w,j⟩ := b.next q pb0
  rw [← status] at w
  by_cases ok : codeFor s = 0
  · obtain ⟨_,_,r,e⟩ := i.proceed v ok
    obtain ⟨_,_,s₁,f⟩ := j.proceed w (same.code.symm.trans ok)
    rw [← coeff] at s₁
    obtain ⟨_,_,_,_,_,_,pa1,pb1⟩ :=
      coeff_pair (h := e.call) (args := e.args) (g := f.call) (other := f.args)
        (canonical := e.canonical) (valid := f.canonical)
        (env := env) (alt := alt) (tick := prefixLength r)
        (board := env.board.of_system r.system) (initial := r.state)
        (bd := alt.board.of_system s₁.system) (init := s₁.state)
        (same.coeff e f)
    obtain ⟨_,_,x,g⟩ := e.next r pa1
    obtain ⟨_,_,y,h⟩ := f.next s₁ pb1
    rw [← fk20] at y
    obtain ⟨_,_,_,_,_,pa2,pb2⟩ :=
      Gate.pair (g.gate west) (h.gate east) env alt (prefixLength x) (env.board.of_system x.system) x.state (alt.board.of_system y.system) y.state
        (same.fk20 g h west east (same.world west east image fit) image)
    obtain ⟨_,_,z,l⟩ := g.next x west pa2
    obtain ⟨_,_,w,m⟩ := h.next y east pb2
    rw [← success] at w
    exact ⟨_,same.exit z w l m⟩
  · have bad : codeFor t ≠ 0 := by rw [← same.code];exact ok
    exact ⟨_,same.exit v w (i.failed (st := st) ok) (j.failed (st := otherSetup) bad)⟩

#print axioms paired

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
