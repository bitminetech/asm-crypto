import Proofs.KzgExtendedCells.RISCVSwap
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Reg reg_put Access memoryEvent)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.Kzg.Fft (Represents cells)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope AccessEvent CallAccess)
open Crypto.RISCV64 (memoryEvent)

variable {base : Addr} {a : Call base} {env : Environment base a.cpu} {b : Call base} {other : Environment base b.cpu} {u out : CPU} {k : Nat} {es f : Trace} {m n : Machine}

theorem encoding_pair {v : CPU} (shared : PublicCall a b)
    (p : Checked a env k es m u) (q : Checked b other k es n v)
    (left : Transformed base a.cpu u) (right : Transformed base b.cpu v) :
    ∃ events j l x y, Checked a env (k + 1 + 8192 * iterationBound) events j x ∧
      Checked b other (k + 1 + 8192 * iterationBound) events l y ∧
      Loop base a.cpu x 8192 ∧ Loop base b.cpu y 8192 := by
  obtain ⟨mA,entryA,enterA,startA⟩ := Transformed.beginLoop (tick := es.length) a.ready env (env.board.of_system p.system) p.state left
  obtain ⟨mB,entryB,enterB,startB⟩ := Transformed.beginLoop (tick := es.length) b.ready other (other.board.of_system q.system) q.state right
  have pathA := p.step enterA (j := 1) rfl
  have pathB := q.step enterB (j := 1) rfl
  let tick := (es ++ initTrace base).length
  have arr : poly a.cpu = poly b.cpu := by simp only [poly,shared.destination]
  have dst : output a.cpu = output b.cpu := by simp only [output,shared.outputPtr]
  obtain ⟨obs,j,l,x,y,sa,sb,lastA,lastB⟩ :=
    sweep_pair (c := a.ready) (d := b.ready) (env := env) (e := other)
      a.encoder b.encoder shared.stack arr dst 8192 (i := 0) rfl tick
      (env.board.of_system pathA.system) pathA.state (other.board.of_system pathB.system) pathB.state
      startA startB
  exact ⟨_,j,l,x,y,pathA.end_loop sa,pathB.end_loop sb,lastA,lastB⟩

def SailExecution {base : Addr} (a : Call base) (env : Environment base a.cpu) (events : Trace) (out : CPU) : Prop :=
  ∃ es f m n u, events = es ++ f ∧ History a env es m u ∧ Loop base a.cpu u 8192 ∧
    SailWrapper env.schedule es.length m u f n out ∧
    StateAgrees n out ∧ SystemRegistersAgree env.machine n

theorem finish_pair {v : CPU} (shared : PublicCall a b)
    (p : Checked a env k es m u) (q : Checked b other k es n v)
    (left : Loop base a.cpu u 8192) (right : Loop base b.cpu v 8192) :
    ∃ events j l x y, Checked a env (k + finishBound) events j x ∧
      Checked b other (k + finishBound) events l y ∧
      Result base a.cpu x ∧ Result base b.cpu y ∧
      SailExecution a env events x ∧ SailExecution b other events y := by
  have pcA : u.pc = base + 146#64 := left.pc
  have pcB : v.pc = base + 146#64 := right.pc
  obtain ⟨fa,j,x,endA⟩ := left.payload.stable.finish a.ready env es.length pcA (left.done rfl)
    p.state (env.board.of_system p.system)
  obtain ⟨fb,l,y,endB⟩ := right.payload.stable.finish b.ready other es.length pcB (right.done rfl)
    q.state (other.board.of_system q.system)
  have same : fa = fb := by rw [endA.tracePublic,endB.tracePublic,shared.stack]
  subst fb
  obtain ⟨ca,ra⟩ := p.finish left endA
  obtain ⟨cb,rb⟩ := q.finish right endB
  exact ⟨_,j,l,x,y,ca,cb,ra,rb,
    ⟨es,fa,m,j,u,rfl,p.path,left,endA.ran,ca.state,ca.system⟩,
    ⟨es,fa,n,l,v,rfl,q.path,right,endB.ran,cb.state,cb.system⟩⟩

def budget (k : Nat) :=
  k + 7 + Fft.RISCV64.instructionBound 13 + 6 + (2 + Crypto.KzgBitReversal.RISCV64.stepBound 13 32) +
    1 + 8192 * iterationBound + finishBound

theorem complete_pair {v : CPU} (shared : PublicCall a b)
    (p : Checked a env k es m u) (q : Checked b other k es n v)
    (left : Prepared base a.cpu u) (right : Prepared base b.cpu v) :
    ∃ events j l x y, Checked a env (budget k) events j x ∧
      Checked b other (budget k) events l y ∧
      Result base a.cpu x ∧ Result base b.cpu y ∧
      SailExecution a env events x ∧ SailExecution b other events y := by
  obtain ⟨_,_,_,_,_,a1,b1,r1,s1⟩ := fft_pair shared p q left right
  obtain ⟨_,_,_,_,_,a2,b2,r2,s2⟩ := reverse_pair shared a1 b1 r1 s1
  obtain ⟨_,_,_,_,_,a3,b3,r3,s3⟩ := encoding_pair shared a2 b2 r2 s2
  exact finish_pair shared a3 b3 r3 s3

def stepBound := budget (startBound + Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.stepBound 8192)

end Crypto.Kzg.ExtendedCells.RISCV64
