import Proofs.KzgVerifyBlobKzgProofBatch.RISCVGeneratorMul

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.GeneratorMul
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.BlsG1Double (pointRegion readPoint decode coordinates pointValue)
open Crypto.Kzg.G1Fft (HasPoint)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.BatchInverse (residue)
open EthLib.Cryptography.Bls (G1)


structure Effect (ctx : Context) (r : Region) (s t : CPU) : Prop where
  pc : t.pc = link ctx
  sp : t.reg 2 = s.reg 2
  frame : ∀ q, r.Contains q → ¬(multiple r).Contains q → t.mem.cells q = s.mem.cells q
  value : pointValue t.mem (multiple r).base = coordinates (Crypto.BlsG1Mul.reference
    (residue s.mem (scalar r).base) (decode (readPoint s.mem (tmp r).base)))
  outside : ∀ q, ¬(Crypto.HMACSHA256.stackRegion (s.reg 2) 2048).Contains q →
    ¬(multiple r).Contains q → t.mem.cells q = s.mem.cells q
  saved : t.reg 9 = s.reg 9 ∧
    t.reg 18 = s.reg 18 ∧
    t.reg 19 = s.reg 19 ∧
    t.reg 20 = s.reg 20 ∧
    t.reg 21 = s.reg 21 ∧
    t.reg 22 = s.reg 22 ∧
    t.reg 23 = s.reg 23 ∧
    t.reg 25 = s.reg 25 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 27 = s.reg 27 ∧
    t.reg 8 = s.reg 8 ∧
    t.reg 24 = s.reg 24

variable {ctx : Context} {v : Input} {r : Region} {a : Batch} {i n cap : Nat} {s t : CPU}
    {row : Values}

theorem Effect.result (h : Effect ctx r s t) (ready : Ready r v.capacity v.blobs.size)
    (before : Differences.Current v r s.mem a i row)
    (input : residue s.mem (scalar r).base = (-row.y).val)
    (gen : HasPoint s.mem (tmp r) G1.generator) :
    Differences.Current v r t.mem a i row ∧ HasPoint t.mem (multiple r) (product row) :=
  before.multiply ready input gen h.value h.frame

#print axioms Effect.result


open Crypto.BlsG1Mul.Standard.RISCV64
abbrev Path (_ctx : Context) (s : CPU) (e : Events) (t : CPU) :=
  Crypto.RISCV64.Linked.Replay (imagesAt s) s e t

theorem Site.effect (h : Site ctx r s)
    (ret : Crypto.BlsG1Double.RISCV64.ReturnFacts s t)
    (frame : ∀ u, ¬(entryStack s).Contains u → ¬(pointRegion (s.reg 12#5)).Contains u →
      t.mem.cells u = s.mem.cells u)
    (value : pointValue t.mem (s.reg 12#5) = coordinates (Crypto.BlsG1Mul.reference
      (readLimbs s.mem (s.reg 11#5)).value (decode (readPoint s.mem (s.reg 10#5))))) :
    Effect ctx r s t := by
  rw [h.src,h.exp,h.dst] at value
  rw [h.dst] at frame
  exact ⟨ret.pc.trans h.ret,ret.sp,
    fun q hit => frame q (fun bad => h.away q ⟨bad,hit⟩),value,frame,
    ⟨ret.saved 2, ret.saved 3, ret.saved 4, ret.saved 5, ret.saved 6, ret.saved 7, ret.saved 8, ret.saved 10, ret.saved 11, ret.saved 12, ret.saved 1, ret.saved 9⟩⟩

theorem Site.pair (h : Site ctx r s) (j : Site ctx r t) (ready : Ready r cap n)
    (sp : s.reg 2 = t.reg 2)
    (gen : HasPoint s.mem (tmp r) G1.generator)
    (gen' : HasPoint t.mem (tmp r) G1.generator) :
    ∃ e u v, List.length e ≤ Crypto.Kzg.G1Fft.RISCV64.Session.Multiply.cost ∧
      Path ctx s e u ∧ Path ctx t e v ∧ Effect ctx r s u ∧ Effect ctx r t v := by
  let x := h.child ready gen
  let y := j.child ready gen'
  have first := h.src.trans j.src.symm
  have second := h.exp.trans j.exp.symm
  have dst := h.dst.trans j.dst.symm
  have here := h.pc.trans j.pc.symm
  obtain ⟨u,v,e,left,right,_,_,ru,rv,_,_,vu,vv,_,_,fu,fv,len⟩ :=
    Crypto.BlsG1Mul.Standard.RISCV64.ambient_entry_return_pair s t x.resources y.resources
      (Crypto.BlsG1Mul.Standard.RISCV64.caller_input x) (Crypto.BlsG1Mul.Standard.RISCV64.caller_input y) x.curve y.curve here sp dst second first
  rw [Crypto.BlsG1Mul.Standard.RISCV64.images_public _ _ here] at right
  exact ⟨_,_,_,len.le,left,right,h.effect ru fu vu,
    j.effect rv fv vv⟩

#print axioms Site.effect
#print axioms Site.pair

end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.GeneratorMul
