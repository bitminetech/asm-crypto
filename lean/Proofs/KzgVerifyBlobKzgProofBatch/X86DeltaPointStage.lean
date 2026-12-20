import Proofs.KzgVerifyBlobKzgProofBatch.X86PointAccess

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointFront
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.Kzg.G1Fft (HasPoint same_point)
open EthLib.Cryptography.Bls (G1)
open Crypto.Kzg.BatchInverse (residue scalar_same)

structure Trace where
  args : Events
  body : Events

def Trace.steps (trace : Trace) := trace.args.length + trace.body.length

inductive MulRun (ctx : Context) (r : Region) (n i : Nat) (s : Cpu) : Trace → Cpu → Prop where
  | mk {body u} (h : MulSetup ctx r n i s)
      (path : GeneratorMul.Path ctx h.cpu body u)
      (effect : GeneratorMul.Effect ctx r h.cpu u)
      (bound : body.length ≤ GeneratorMul.limit ctx) :
    MulRun ctx r n i s ⟨headLog ctx .mul s,body⟩ u

inductive SumRun (ctx : Context) (r : Region) (n i : Nat) (p : Bool) (s : Cpu) :
    Trace → Cpu → Prop where
  | mk {body u} (h : SumSetup ctx r n i p s)
      (path : PointAdd.Path ctx p h.cpu body u)
      (effect : PointAdd.Effect ctx r n i p h.cpu u)
      (bound : body.length ≤ PointAdd.limit ctx) :
    SumRun ctx r n i p s ⟨headLog ctx (addition p) s,body⟩ u

variable {ctx : Context} {r : Region} {n cap i : Nat} {s t u : Cpu} {p : Bool}
    {v : Input} {a : Batch} {x y b c : Point} {row : Values} {trace : Trace}

theorem MulSetup.generator (h : MulSetup ctx r n i s) (ready : Ready r cap n)
    (gen : HasPoint (byteView s.mem) (tmp r) G1.generator) :
    HasPoint (byteView h.cpu.mem) (tmp r) G1.generator := by
  have ok := ready.usable 524784 144 (by decide) (by have := ready.space;omega)
  exact gen.move (same_point ok.valid rfl (fun q hit => h.keeps q (ok.inside q hit)))

theorem MulSetup.pair (h : MulSetup ctx r n i s) (g : MulSetup ctx r n i t)
    (ready : Ready r cap n) (same : PointArgs.sp s = PointArgs.sp t)
    (one : HasPoint (byteView s.mem) (tmp r) G1.generator)
    (two : HasPoint (byteView t.mem) (tmp r) G1.generator) :
    ∃ tr u z, MulRun ctx r n i s tr u ∧ MulRun ctx r n i t tr z := by
  obtain ⟨head,stack⟩ := h.toFront.pair g.toFront same
  obtain ⟨body,u,z,cost,l,r',f,k⟩ := h.site.pair g.site ready stack
    (h.generator ready one) (g.generator ready two)
  refine ⟨_,u,z,.mk h l f cost,?_⟩
  rw [head]
  exact .mk g r' k cost

theorem MulRun.result (h : MulRun ctx r v.blobs.size i s trace u)
    (ready : Ready r v.capacity v.blobs.size)
    (before : Differences.Current v r (byteView s.mem) a i row)
    (input : residue (byteView s.mem) (scalar r).base = (-row.y).val)
    (gen : HasPoint (byteView s.mem) (tmp r) G1.generator) :
    u.rip = GeneratorMul.link ctx ∧ PointArgs.sp u = PointArgs.sp s ∧
    Differences.Current v r (byteView u.mem) a i row ∧ HasPoint (byteView u.mem) (multiple r) (product row) ∧
    trace.steps ≤ 8 + GeneratorMul.limit ctx := by
  cases h with
  | mk site path effect bound =>
    have ok := ready.usable 524320 32 (by decide) (by have := ready.space;omega)
    have eq := (scalar_same ok.valid rfl (fun q hit => site.keeps q (ok.inside q hit))).trans input
    obtain ⟨after,val⟩ := effect.result ready (site.current ready before) eq (site.generator ready gen)
    refine ⟨effect.pc,?_,after,val,Nat.add_le_add (length ctx _ _) bound⟩
    rw [effect.sp,site.stack];bv_omega

theorem SumSetup.points (h : SumSetup ctx r n i p s) (ready : Ready r cap n)
    (inputs : Addition.Inputs r n i p (byteView s.mem) x y) :
    Addition.Inputs r n i p (byteView h.cpu.mem) x y := by
  have room := ready.space
  have lt := inputs.index
  have l := ready.usable (Addition.first p n i) 144
    (by cases p <;> simp [Addition.first]; omega)
    (by cases p <;> simp [Addition.first] at lt ⊢ <;> omega)
  have k := ready.usable (Addition.second p) 144
    (by cases p <;> decide) (by cases p <;> simp [Addition.second] <;> omega)
  exact ⟨lt,inputs.one.move (same_point l.valid rfl (fun q hit => h.keeps q (l.inside q hit))),
    inputs.two.move (same_point k.valid rfl (fun q hit => h.keeps q (k.inside q hit)))⟩

theorem SumSetup.pair (h : SumSetup ctx r n i p s) (g : SumSetup ctx r n i p t)
    (ready : Ready r cap n) (same : PointArgs.sp s = PointArgs.sp t)
    (one : Addition.Inputs r n i p (byteView s.mem) x y)
    (two : Addition.Inputs r n i p (byteView t.mem) b c) :
    ∃ tr u z, SumRun ctx r n i p s tr u ∧ SumRun ctx r n i p t tr z := by
  obtain ⟨head,stack⟩ := h.toFront.pair g.toFront same
  obtain ⟨body,u,z,cost,l,r',f,k⟩ := h.site.pair g.site ready stack
    (h.points ready one) (g.points ready two)
  refine ⟨_,u,z,.mk h l f cost,?_⟩
  rw [head]
  exact .mk g r' k cost

theorem SumRun.result (h : SumRun ctx r v.blobs.size i false s trace u)
    (ready : Ready r v.capacity v.blobs.size)
    (before : Differences.Current v r (byteView s.mem) a i row)
    (input : HasPoint (byteView s.mem) (multiple r) (product row)) :
    u.rip = PointAdd.link ctx false ∧ PointArgs.sp u = PointArgs.sp s ∧
    Differences.Progress v r (byteView u.mem) a (i+1) ∧ trace.steps ≤ 8 + PointAdd.limit ctx := by
  cases h with
  | mk site path effect bound =>
    have inputs : Addition.Inputs r v.blobs.size i false (byteView s.mem) row.commitment (product row) :=
      ⟨fun _ => before.lt,before.operands.1,input⟩
    have value := effect.advance ready (site.current ready before) (site.points ready inputs).two
    refine ⟨effect.pc,?_,value,Nat.add_le_add (length ctx _ _) bound⟩
    rw [effect.sp,site.stack];bv_omega

#print axioms MulSetup.generator
#print axioms MulSetup.pair
#print axioms MulRun.result
#print axioms SumSetup.points
#print axioms SumSetup.pair
#print axioms SumRun.result
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointFront
