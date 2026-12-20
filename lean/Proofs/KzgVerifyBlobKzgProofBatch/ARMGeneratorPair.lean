import Proofs.KzgVerifyBlobKzgProofBatch.ARMGeneratorMul

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.GeneratorMul
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.BlsG1Double (pointRegion readPoint decode coordinates pointValue)
open Crypto.Kzg.G1Fft (HasPoint)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.BatchInverse (residue)
open EthLib.Cryptography.Bls (G1)


structure Effect (ctx : Context) (r : Region) (s t : State) : Prop where
  pc : t.pc = link ctx
  sp : t.sp = s.sp
  frame : ∀ q, r.Contains q → ¬(multiple r).Contains q → t.mem.cells q = s.mem.cells q
  value : pointValue t.mem (multiple r).base = coordinates (Crypto.BlsG1Mul.reference
    (residue s.mem (scalar r).base) (decode (readPoint s.mem (tmp r).base)))
  outside : ∀ q, ¬(Crypto.HMACSHA256.stackRegion (s.sp) 1952).Contains q →
    ¬(multiple r).Contains q → t.mem.cells q = s.mem.cells q
  saved : t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x28 = s.readReg64 .x28
  live : t.status = .Running

variable {ctx : Context} {v : Input} {r : Region} {a : Batch} {i n cap : Nat} {s t : State}
    {row : Values}

theorem Effect.result (h : Effect ctx r s t) (ready : Ready r v.capacity v.blobs.size)
    (before : Differences.Current v r s.mem a i row)
    (input : residue s.mem (scalar r).base = (-row.y).val)
    (gen : HasPoint s.mem (tmp r) G1.generator) :
    Differences.Current v r t.mem a i row ∧ HasPoint t.mem (multiple r) (product row) :=
  before.multiply ready input gen h.value h.frame

#print axioms Effect.result


open Crypto.BlsG1Mul.ARM64.Standard
abbrev Path (ctx : Context) (s : State) (e : Events) (t : State) :=
  Crypto.BlsG1Mul.ARM64.Standard.LinkedExecution (target ctx) s e t

theorem Site.effect (h : Site ctx r s)
    (ret : Crypto.BlsG1Double.ARM64.ReturnFacts s t)
    (frame : ∀ u, ¬(outerStack s).Contains u → ¬(entryOutput s).Contains u →
      t.mem.cells u = s.mem.cells u)
    (value : pointValue t.mem (s.readReg64 .x2) = coordinates (Crypto.BlsG1Mul.reference
      (readLimbs s.mem (s.readReg64 .x1)).value (decode (readPoint s.mem (s.readReg64 .x0))))) :
    Effect ctx r s t := by
  rw [h.src,h.exp,h.dst] at value
  rw [entryOutput,h.dst] at frame
  exact ⟨ret.returns.trans h.ret,ret.stack,
    fun q hit => frame q (fun bad => h.away q ⟨bad,hit⟩),value,frame,
    ⟨ret.saved 2, ret.saved 3, ret.saved 4, ret.saved 5, ret.saved 6, ret.saved 7, ret.saved 8, ret.saved 9, ret.saved 11⟩, ret.live⟩

theorem Site.pair (h : Site ctx r s) (j : Site ctx r t) (ready : Ready r cap n)
    (sp : s.sp = t.sp)
    (gen : HasPoint s.mem (tmp r) G1.generator)
    (gen' : HasPoint t.mem (tmp r) G1.generator) :
    ∃ e u v, List.length e ≤ Crypto.Kzg.G1Fft.ARM64.Session.Multiply.cost ∧
      Path ctx s e u ∧ Path ctx t e v ∧ Effect ctx r s u ∧ Effect ctx r t v := by
  let x := h.child ready gen
  let y := j.child ready gen'
  have first := h.src.trans j.src.symm
  have second := h.exp.trans j.exp.symm
  have dst := h.dst.trans j.dst.symm
  have lk := h.ret.trans j.ret.symm
  have hv : Crypto.BlsG1Mul.ARM64.Standard.SamePublic s t := ⟨sp,dst,first,second,lk⟩
  obtain ⟨u,v,e,left,right,len,vu,vv,ru,rv,_,_,fu,fv⟩ := Crypto.BlsG1Mul.ARM64.Standard.functional_trace hv
    x.pc y.pc x.loaded y.loaded x.live y.live x.aligned y.aligned x.memory y.memory x.code y.code
    x.canonical y.canonical
  exact ⟨_,_,_,len.le,left,right,h.effect ru fu vu,
    j.effect rv fv vv⟩

#print axioms Site.effect
#print axioms Site.pair

end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.GeneratorMul
