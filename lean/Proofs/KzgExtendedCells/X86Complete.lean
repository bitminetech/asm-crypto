import Proofs.KzgExtendedCells.X86Swap
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read abiPlatform)
open Crypto.Kzg.FrInverse.X86_64 (framed framed_stack framed_pc)
open Crypto.X86_64 (byteView_write64)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.Kzg.Fft (Represents cells)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.X86_64 (Event)
open Crypto.Baseline (BorrowScope AccessEvent CallAccess)
open Crypto.X86_64 (ReportedAccess)

variable {profile : Profile} {base : Val} {a : Call profile base} {env : Environment a.ready} {b : Call profile base} {other : Environment b.ready} {u out : Cpu} {k : Nat} {es f : Trace}

theorem encoding_pair {v : Cpu} (shared : PublicCall a b)
    (p : Checked a env k es u) (q : Checked b other k es v)
    (left : Transformed profile base a.cpu u) (right : Transformed profile base b.cpu v) :
    ∃ events x y, Checked a env (k + 1 + 8192 * iterationBound) events x ∧
      Checked b other (k + 1 + 8192 * iterationBound) events y ∧
      Loop profile base a.cpu x 8192 ∧ Loop profile base b.cpu y 8192 := by
  obtain ⟨entryA,enterA,startA⟩ := Transformed.beginLoop (tick := es.length) a.ready env left
  obtain ⟨entryB,enterB,startB⟩ := Transformed.beginLoop (tick := es.length) b.ready other right
  have pathA := p.step enterA (j := 1) rfl
  have pathB := q.step enterB (j := 1) rfl
  let tick := (es ++ initTrace base).length
  have arr : poly a.cpu = poly b.cpu := by simp only [poly,shared.destination]
  have dst : output a.cpu = output b.cpu := by simp only [output,shared.outputPtr]
  obtain ⟨obs,x,y,sa,sb,lastA,lastB⟩ :=
    sweep_pair (c := a.ready) (d := b.ready) (env := env) (e := other)
      a.encoder b.encoder shared.stack arr dst 8192 (i := 0) rfl tick

      startA startB
  exact ⟨_,x,y,pathA.end_loop sa,pathB.end_loop sb,lastA,lastB⟩

def Scheduled {profile : Profile} {base : Val} (a : Call profile base) (env : Environment a.ready) (events : Trace) (out : Cpu) : Prop :=
  ∃ es f u, events = es ++ f ∧ History a env es u ∧ Loop profile base a.cpu u 8192 ∧
    Crypto.X86_64.Linked.LinkedSchedule (family profile base) a.ready.authority env es.length u f out

theorem finish_pair {v : Cpu} (shared : PublicCall a b)
    (p : Checked a env k es u) (q : Checked b other k es v)
    (left : Loop profile base a.cpu u 8192) (right : Loop profile base b.cpu v 8192) :
    ∃ events x y, Checked a env (k + finishBound) events x ∧
      Checked b other (k + finishBound) events y ∧
      Result profile base a.cpu x ∧ Result profile base b.cpu y ∧
      Scheduled a env events x ∧ Scheduled b other events y := by
  have pcA : u.rip = base + 148#64 := left.pc
  have pcB : v.rip = base + 148#64 := right.pc
  obtain ⟨fa,x,endA⟩ := left.payload.stable.finish a.ready env es.length pcA left.stack (left.done rfl)
  obtain ⟨fb,y,endB⟩ := right.payload.stable.finish b.ready other es.length pcB right.stack (right.done rfl)
  have stack := left.stack.trans ((congrArg (· - 56#64) shared.stack).trans right.stack.symm)
  have same : fa = fb := endA.nativeTrace.trans
    ((Crypto.Kzg.FrPow.X86_64.return_public 8#64 left.payload.stable.live right.payload.stable.live
      (pcA.trans pcB.symm) stack).trans endB.nativeTrace.symm)
  subst fb
  obtain ⟨ca,ra⟩ := p.finish left endA
  obtain ⟨cb,rb⟩ := q.finish right endB
  exact ⟨_,x,y,ca,cb,ra,rb,
    ⟨es,fa,u,rfl,p.path,left,endA.ran⟩,
    ⟨es,fa,v,rfl,q.path,right,endB.ran⟩⟩

def budget (k : Nat) :=
  k + 5 + Fft.X86_64.instructionBound 13 + 4 + (Crypto.KzgBitReversal.X86_64.stepBound 13 32) +
    1 + 8192 * iterationBound + finishBound

theorem complete_pair {v : Cpu} (shared : PublicCall a b)
    (p : Checked a env k es u) (q : Checked b other k es v)
    (left : Prepared profile base a.cpu u) (right : Prepared profile base b.cpu v) :
    ∃ events x y, Checked a env (budget k) events x ∧
      Checked b other (budget k) events y ∧
      Result profile base a.cpu x ∧ Result profile base b.cpu y ∧
      Scheduled a env events x ∧ Scheduled b other events y := by
  obtain ⟨_,_,_,a1,b1,r1,s1⟩ := fft_pair shared p q left right
  obtain ⟨_,_,_,a2,b2,r2,s2⟩ := reverse_pair shared a1 b1 r1 s1
  obtain ⟨_,_,_,a3,b3,r3,s3⟩ := encoding_pair shared a2 b2 r2 s2
  exact finish_pair shared a3 b3 r3 s3

def stepBound := budget (startBound + Crypto.Kzg.RootsOfUnity.Qualified.X86_64.stepBound 8192)

end Crypto.Kzg.ExtendedCells.X86_64
